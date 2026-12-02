import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part041
import Frankl.CertificateFeatureReplay.Part039
import Frankl.CertificateActiveSets.Part028
import Frankl.CertificateActiveSets.Part029
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
import Frankl.CertificateDerivativeRegions.Part046
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1312_0_0j0 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t0
private theorem n1312_0_0j1 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t1
private theorem n1312_0_0j2 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t2
private theorem n1312_0_0j3 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t3
private theorem n1312_0_0j5 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t5
private theorem n1312_0_0j6 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1312_0_0v (fun _ => activeSpan113) n1312_0_0t6
private theorem n1312_0_0j7 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t7
private theorem n1312_0_0j8 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t8
private theorem n1312_0_0j9 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t9
private theorem n1312_0_0j10 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1312_0_0v (by simp) n1312_0_0t10
private theorem n1312_0_0j4 : SpanFeatureComponent (atomOwner ⟨1312,by decide⟩) 113 (⟨6303673,11059200,by decide,by decide⟩ : ℚ) (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1312_valid endpointValue1313_valid endpointPass1312_4
theorem atomReplay1312 : Numerics.SpanFeatureBounds (atomOwner ⟨1312,by decide⟩) (atomSpan ⟨1312,by decide⟩) (atomLeft ⟨1312,by decide⟩) (atomRight ⟨1312,by decide⟩) := by
  have hs : atomSpan ⟨1312,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1312,by decide⟩ = (⟨6303673,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1312,by decide⟩ = (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1312_0_0j0
  · exact n1312_0_0j1
  · exact n1312_0_0j2
  · exact n1312_0_0j3
  · exact n1312_0_0j4
  · exact n1312_0_0j5
  · exact n1312_0_0j6
  · exact n1312_0_0j7
  · exact n1312_0_0j8
  · exact n1312_0_0j9
  · exact n1312_0_0j10
private theorem n1313_0_0j0 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t0
private theorem n1313_0_0j1 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t1
private theorem n1313_0_0j2 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t2
private theorem n1313_0_0j3 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t3
private theorem n1313_0_0j5 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t5
private theorem n1313_0_0j6 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1313_0_0v (fun _ => activeSpan113) n1313_0_0t6
private theorem n1313_0_0j7 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t7
private theorem n1313_0_0j8 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t8
private theorem n1313_0_0j9 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t9
private theorem n1313_0_0j10 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1313_0_0v (by simp) n1313_0_0t10
private theorem n1313_0_0j4 : SpanFeatureComponent (atomOwner ⟨1313,by decide⟩) 113 (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1313_valid endpointValue1314_valid endpointPass1313_4
theorem atomReplay1313 : Numerics.SpanFeatureBounds (atomOwner ⟨1313,by decide⟩) (atomSpan ⟨1313,by decide⟩) (atomLeft ⟨1313,by decide⟩) (atomRight ⟨1313,by decide⟩) := by
  have hs : atomSpan ⟨1313,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1313,by decide⟩ = (⟨956291837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1313,by decide⟩ = (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1313_0_0j0
  · exact n1313_0_0j1
  · exact n1313_0_0j2
  · exact n1313_0_0j3
  · exact n1313_0_0j4
  · exact n1313_0_0j5
  · exact n1313_0_0j6
  · exact n1313_0_0j7
  · exact n1313_0_0j8
  · exact n1313_0_0j9
  · exact n1313_0_0j10
private theorem n1314_0_0j0 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t0
private theorem n1314_0_0j1 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t1
private theorem n1314_0_0j2 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t2
private theorem n1314_0_0j3 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t3
private theorem n1314_0_0j5 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t5
private theorem n1314_0_0j6 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1314_0_0v (fun _ => activeSpan113) n1314_0_0t6
private theorem n1314_0_0j7 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t7
private theorem n1314_0_0j8 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t8
private theorem n1314_0_0j9 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t9
private theorem n1314_0_0j10 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1314_0_0v (by simp) n1314_0_0t10
private theorem n1314_0_0j4 : SpanFeatureComponent (atomOwner ⟨1314,by decide⟩) 113 (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1314_valid endpointValue1315_valid endpointPass1314_4
theorem atomReplay1314 : Numerics.SpanFeatureBounds (atomOwner ⟨1314,by decide⟩) (atomSpan ⟨1314,by decide⟩) (atomLeft ⟨1314,by decide⟩) (atomRight ⟨1314,by decide⟩) := by
  have hs : atomSpan ⟨1314,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1314,by decide⟩ = (⟨3227489047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1314,by decide⟩ = (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1314_0_0j0
  · exact n1314_0_0j1
  · exact n1314_0_0j2
  · exact n1314_0_0j3
  · exact n1314_0_0j4
  · exact n1314_0_0j5
  · exact n1314_0_0j6
  · exact n1314_0_0j7
  · exact n1314_0_0j8
  · exact n1314_0_0j9
  · exact n1314_0_0j10
private theorem n1315_0_0j0 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t0
private theorem n1315_0_0j1 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t1
private theorem n1315_0_0j2 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t2
private theorem n1315_0_0j3 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t3
private theorem n1315_0_0j5 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t5
private theorem n1315_0_0j6 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1315_0_0v (fun _ => activeSpan113) n1315_0_0t6
private theorem n1315_0_0j7 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t7
private theorem n1315_0_0j8 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t8
private theorem n1315_0_0j9 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t9
private theorem n1315_0_0j10 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1315_0_0v (by simp) n1315_0_0t10
private theorem n1315_0_0j4 : SpanFeatureComponent (atomOwner ⟨1315,by decide⟩) 113 (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) (⟨14942113,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1315_valid endpointValue1316_valid endpointPass1315_4
theorem atomReplay1315 : Numerics.SpanFeatureBounds (atomOwner ⟨1315,by decide⟩) (atomSpan ⟨1315,by decide⟩) (atomLeft ⟨1315,by decide⟩) (atomRight ⟨1315,by decide⟩) := by
  have hs : atomSpan ⟨1315,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1315,by decide⟩ = (⟨25819942933,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1315,by decide⟩ = (⟨14942113,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1315_0_0j0
  · exact n1315_0_0j1
  · exact n1315_0_0j2
  · exact n1315_0_0j3
  · exact n1315_0_0j4
  · exact n1315_0_0j5
  · exact n1315_0_0j6
  · exact n1315_0_0j7
  · exact n1315_0_0j8
  · exact n1315_0_0j9
  · exact n1315_0_0j10
private theorem n1316_0_0j0 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t0
private theorem n1316_0_0j1 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t1
private theorem n1316_0_0j2 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t2
private theorem n1316_0_0j3 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t3
private theorem n1316_0_0j5 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t5
private theorem n1316_0_0j6 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1316_0_0v (fun _ => activeSpan113) n1316_0_0t6
private theorem n1316_0_0j7 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t7
private theorem n1316_0_0j8 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t8
private theorem n1316_0_0j9 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t9
private theorem n1316_0_0j10 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1316_0_0v (by simp) n1316_0_0t10
private theorem n1316_0_0j4 : SpanFeatureComponent (atomOwner ⟨1316,by decide⟩) 113 (⟨14942113,26214400,by decide,by decide⟩ : ℚ) (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1316_valid endpointValue1317_valid endpointPass1316_4
theorem atomReplay1316 : Numerics.SpanFeatureBounds (atomOwner ⟨1316,by decide⟩) (atomSpan ⟨1316,by decide⟩) (atomLeft ⟨1316,by decide⟩) (atomRight ⟨1316,by decide⟩) := by
  have hs : atomSpan ⟨1316,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1316,by decide⟩ = (⟨14942113,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1316,by decide⟩ = (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1316_0_0j0
  · exact n1316_0_0j1
  · exact n1316_0_0j2
  · exact n1316_0_0j3
  · exact n1316_0_0j4
  · exact n1316_0_0j5
  · exact n1316_0_0j6
  · exact n1316_0_0j7
  · exact n1316_0_0j8
  · exact n1316_0_0j9
  · exact n1316_0_0j10
private theorem n1317_0_0j0 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t0
private theorem n1317_0_0j1 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t1
private theorem n1317_0_0j2 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t2
private theorem n1317_0_0j3 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t3
private theorem n1317_0_0j5 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t5
private theorem n1317_0_0j6 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1317_0_0v (fun _ => activeSpan113) n1317_0_0t6
private theorem n1317_0_0j7 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t7
private theorem n1317_0_0j8 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t8
private theorem n1317_0_0j9 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t9
private theorem n1317_0_0j10 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1317_0_0v (by simp) n1317_0_0t10
private theorem n1317_0_0j4 : SpanFeatureComponent (atomOwner ⟨1317,by decide⟩) 113 (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1317_valid endpointValue1318_valid endpointPass1317_4
theorem atomReplay1317 : Numerics.SpanFeatureBounds (atomOwner ⟨1317,by decide⟩) (atomSpan ⟨1317,by decide⟩) (atomLeft ⟨1317,by decide⟩) (atomRight ⟨1317,by decide⟩) := by
  have hs : atomSpan ⟨1317,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1317,by decide⟩ = (⟨25819997363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1317,by decide⟩ = (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1317_0_0j0
  · exact n1317_0_0j1
  · exact n1317_0_0j2
  · exact n1317_0_0j3
  · exact n1317_0_0j4
  · exact n1317_0_0j5
  · exact n1317_0_0j6
  · exact n1317_0_0j7
  · exact n1317_0_0j8
  · exact n1317_0_0j9
  · exact n1317_0_0j10
private theorem n1318_0_0j0 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t0
private theorem n1318_0_0j1 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t1
private theorem n1318_0_0j2 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t2
private theorem n1318_0_0j3 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t3
private theorem n1318_0_0j5 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t5
private theorem n1318_0_0j6 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1318_0_0v (fun _ => activeSpan113) n1318_0_0t6
private theorem n1318_0_0j7 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t7
private theorem n1318_0_0j8 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t8
private theorem n1318_0_0j9 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t9
private theorem n1318_0_0j10 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1318_0_0v (by simp) n1318_0_0t10
private theorem n1318_0_0j4 : SpanFeatureComponent (atomOwner ⟨1318,by decide⟩) 113 (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1318_valid endpointValue1319_valid endpointPass1318_4
theorem atomReplay1318 : Numerics.SpanFeatureBounds (atomOwner ⟨1318,by decide⟩) (atomSpan ⟨1318,by decide⟩) (atomLeft ⟨1318,by decide⟩) (atomRight ⟨1318,by decide⟩) := by
  have hs : atomSpan ⟨1318,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1318,by decide⟩ = (⟨3227502653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1318,by decide⟩ = (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1318_0_0j0
  · exact n1318_0_0j1
  · exact n1318_0_0j2
  · exact n1318_0_0j3
  · exact n1318_0_0j4
  · exact n1318_0_0j5
  · exact n1318_0_0j6
  · exact n1318_0_0j7
  · exact n1318_0_0j8
  · exact n1318_0_0j9
  · exact n1318_0_0j10
private theorem n1319_0_0j0 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t0
private theorem n1319_0_0j1 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t1
private theorem n1319_0_0j2 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t2
private theorem n1319_0_0j3 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t3
private theorem n1319_0_0j5 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t5
private theorem n1319_0_0j6 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1319_0_0v (fun _ => activeSpan113) n1319_0_0t6
private theorem n1319_0_0j7 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t7
private theorem n1319_0_0j8 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t8
private theorem n1319_0_0j9 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t9
private theorem n1319_0_0j10 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1319_0_0v (by simp) n1319_0_0t10
private theorem n1319_0_0j4 : SpanFeatureComponent (atomOwner ⟨1319,by decide⟩) 113 (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) (⟨50429809,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1319_valid endpointValue1320_valid endpointPass1319_4
theorem atomReplay1319 : Numerics.SpanFeatureBounds (atomOwner ⟨1319,by decide⟩) (atomSpan ⟨1319,by decide⟩) (atomLeft ⟨1319,by decide⟩) (atomRight ⟨1319,by decide⟩) := by
  have hs : atomSpan ⟨1319,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1319,by decide⟩ = (⟨956297883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1319,by decide⟩ = (⟨50429809,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1319_0_0j0
  · exact n1319_0_0j1
  · exact n1319_0_0j2
  · exact n1319_0_0j3
  · exact n1319_0_0j4
  · exact n1319_0_0j5
  · exact n1319_0_0j6
  · exact n1319_0_0j7
  · exact n1319_0_0j8
  · exact n1319_0_0j9
  · exact n1319_0_0j10
private theorem n1320_0_0j0 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t0
private theorem n1320_0_0j1 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t1
private theorem n1320_0_0j2 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t2
private theorem n1320_0_0j3 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t3
private theorem n1320_0_0j5 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t5
private theorem n1320_0_0j6 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1320_0_0v (fun _ => activeSpan113) n1320_0_0t6
private theorem n1320_0_0j7 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t7
private theorem n1320_0_0j8 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t8
private theorem n1320_0_0j9 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t9
private theorem n1320_0_0j10 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1320_0_0v (by simp) n1320_0_0t10
private theorem n1320_0_0j4 : SpanFeatureComponent (atomOwner ⟨1320,by decide⟩) 113 (⟨50429809,88473600,by decide,by decide⟩ : ℚ) (⟨119537473,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1320_valid endpointValue1321_valid endpointPass1320_4
theorem atomReplay1320 : Numerics.SpanFeatureBounds (atomOwner ⟨1320,by decide⟩) (atomSpan ⟨1320,by decide⟩) (atomLeft ⟨1320,by decide⟩) (atomRight ⟨1320,by decide⟩) := by
  have hs : atomSpan ⟨1320,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1320,by decide⟩ = (⟨50429809,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1320,by decide⟩ = (⟨119537473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1320_0_0j0
  · exact n1320_0_0j1
  · exact n1320_0_0j2
  · exact n1320_0_0j3
  · exact n1320_0_0j4
  · exact n1320_0_0j5
  · exact n1320_0_0j6
  · exact n1320_0_0j7
  · exact n1320_0_0j8
  · exact n1320_0_0j9
  · exact n1320_0_0j10
private theorem n1321_0_0j0 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t0
private theorem n1321_0_0j1 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t1
private theorem n1321_0_0j2 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t2
private theorem n1321_0_0j3 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t3
private theorem n1321_0_0j5 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t5
private theorem n1321_0_0j6 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1321_0_0v (fun _ => activeSpan113) n1321_0_0t6
private theorem n1321_0_0j7 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t7
private theorem n1321_0_0j8 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t8
private theorem n1321_0_0j9 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t9
private theorem n1321_0_0j10 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1321_0_0v (by simp) n1321_0_0t10
private theorem n1321_0_0j4 : SpanFeatureComponent (atomOwner ⟨1321,by decide⟩) 113 (⟨119537473,209715200,by decide,by decide⟩ : ℚ) (⟨403439329,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1321_valid endpointValue1322_valid endpointPass1321_4
theorem atomReplay1321 : Numerics.SpanFeatureBounds (atomOwner ⟨1321,by decide⟩) (atomSpan ⟨1321,by decide⟩) (atomLeft ⟨1321,by decide⟩) (atomRight ⟨1321,by decide⟩) := by
  have hs : atomSpan ⟨1321,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1321,by decide⟩ = (⟨119537473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1321,by decide⟩ = (⟨403439329,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1321_0_0j0
  · exact n1321_0_0j1
  · exact n1321_0_0j2
  · exact n1321_0_0j3
  · exact n1321_0_0j4
  · exact n1321_0_0j5
  · exact n1321_0_0j6
  · exact n1321_0_0j7
  · exact n1321_0_0j8
  · exact n1321_0_0j9
  · exact n1321_0_0j10
private theorem n1322_0_0j0 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t0
private theorem n1322_0_0j1 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t1
private theorem n1322_0_0j2 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t2
private theorem n1322_0_0j3 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t3
private theorem n1322_0_0j5 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t5
private theorem n1322_0_0j6 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1322_0_0v (fun _ => activeSpan113) n1322_0_0t6
private theorem n1322_0_0j7 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t7
private theorem n1322_0_0j8 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t8
private theorem n1322_0_0j9 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t9
private theorem n1322_0_0j10 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1322_0_0v (by simp) n1322_0_0t10
private theorem n1322_0_0j4 : SpanFeatureComponent (atomOwner ⟨1322,by decide⟩) 113 (⟨403439329,707788800,by decide,by decide⟩ : ℚ) (⟨57,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1322_valid endpointValue1323_valid endpointPass1322_4
theorem atomReplay1322 : Numerics.SpanFeatureBounds (atomOwner ⟨1322,by decide⟩) (atomSpan ⟨1322,by decide⟩) (atomLeft ⟨1322,by decide⟩) (atomRight ⟨1322,by decide⟩) := by
  have hs : atomSpan ⟨1322,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1322,by decide⟩ = (⟨403439329,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1322,by decide⟩ = (⟨57,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1322_0_0j0
  · exact n1322_0_0j1
  · exact n1322_0_0j2
  · exact n1322_0_0j3
  · exact n1322_0_0j4
  · exact n1322_0_0j5
  · exact n1322_0_0j6
  · exact n1322_0_0j7
  · exact n1322_0_0j8
  · exact n1322_0_0j9
  · exact n1322_0_0j10
private theorem n1323_0_0j0 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_0_0v (by simp) n1323_0_0t0
private theorem n1323_0_0j1 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_0_0v (by simp) n1323_0_0t1
private theorem n1323_0_0j2 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_0_0v (by simp) n1323_0_0t2
private theorem n1323_0_0j3 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_0_0v (by simp) n1323_0_0t3
private theorem n1323_0_0j6 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes114) n1323_0_0v (fun _ => activeSpan114) n1323_0_0t6
private theorem n1323_0_0j7 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_0_0v (by simp) n1323_0_0t7
private theorem n1323_0_0j8 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_0_0v (by simp) n1323_0_0t8
private theorem n1323_0_0j9 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_0_0v (by simp) n1323_0_0t9
private theorem n1323_1_0j5 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨77,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_1_0v (by simp) n1323_1_0t5
private theorem n1323_1_1j5 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨77,135,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1323_1_1v (by simp) n1323_1_1t5
private theorem n1323_0_0j5 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1323_1_0j5 n1323_1_1j5
private theorem n1323_0_0j4 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion121.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1323_valid endpointValue1324_valid endpointPass1323_4
private theorem n1323_0_0j10 : SpanFeatureComponent (atomOwner ⟨1323,by decide⟩) 114 (⟨57,100,by decide,by decide⟩ : ℚ) (⟨617,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion369.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1323_valid endpointValue1324_valid endpointPass1323_10
theorem atomReplay1323 : Numerics.SpanFeatureBounds (atomOwner ⟨1323,by decide⟩) (atomSpan ⟨1323,by decide⟩) (atomLeft ⟨1323,by decide⟩) (atomRight ⟨1323,by decide⟩) := by
  have hs : atomSpan ⟨1323,by decide⟩ = 114 := by decide +kernel
  have hl : atomLeft ⟨1323,by decide⟩ = (⟨57,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1323,by decide⟩ = (⟨617,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1323_0_0j0
  · exact n1323_0_0j1
  · exact n1323_0_0j2
  · exact n1323_0_0j3
  · exact n1323_0_0j4
  · exact n1323_0_0j5
  · exact n1323_0_0j6
  · exact n1323_0_0j7
  · exact n1323_0_0j8
  · exact n1323_0_0j9
  · exact n1323_0_0j10
private theorem n1324_0_0j0 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_0_0v (by simp) n1324_0_0t0
private theorem n1324_0_0j1 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_0_0v (by simp) n1324_0_0t1
private theorem n1324_0_0j2 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_0_0v (by simp) n1324_0_0t2
private theorem n1324_0_0j3 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_0_0v (by simp) n1324_0_0t3
private theorem n1324_0_0j6 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes114) n1324_0_0v (fun _ => activeSpan114) n1324_0_0t6
private theorem n1324_0_0j7 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_0_0v (by simp) n1324_0_0t7
private theorem n1324_0_0j8 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_0_0v (by simp) n1324_0_0t8
private theorem n1324_0_0j9 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_0_0v (by simp) n1324_0_0t9
private theorem n1324_3_0j5 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨5853,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_3_0v (by simp) n1324_3_0t5
private theorem n1324_3_1j5 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨5853,10240,by decide,by decide⟩ : ℚ) (⟨98821,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_3_1v (by simp) n1324_3_1t5
private theorem n1324_2_0j5 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨98821,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1324_3_0j5 n1324_3_1j5
private theorem n1324_2_1j5 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨98821,172800,by decide,by decide⟩ : ℚ) (⟨229,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_2_1v (by simp) n1324_2_1t5
private theorem n1324_1_0j5 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨229,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1324_2_0j5 n1324_2_1j5
private theorem n1324_1_1j5 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨229,400,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1324_1_1v (by simp) n1324_1_1t5
private theorem n1324_0_0j5 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1324_1_0j5 n1324_1_1j5
private theorem n1324_0_0j4 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion121.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1324_valid endpointValue1325_valid endpointPass1324_4
private theorem n1324_0_0j10 : SpanFeatureComponent (atomOwner ⟨1324,by decide⟩) 114 (⟨617,1080,by decide,by decide⟩ : ℚ) (⟨1549,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion369.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1324_valid endpointValue1325_valid endpointPass1324_10
theorem atomReplay1324 : Numerics.SpanFeatureBounds (atomOwner ⟨1324,by decide⟩) (atomSpan ⟨1324,by decide⟩) (atomLeft ⟨1324,by decide⟩) (atomRight ⟨1324,by decide⟩) := by
  have hs : atomSpan ⟨1324,by decide⟩ = 114 := by decide +kernel
  have hl : atomLeft ⟨1324,by decide⟩ = (⟨617,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1324,by decide⟩ = (⟨1549,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1324_0_0j0
  · exact n1324_0_0j1
  · exact n1324_0_0j2
  · exact n1324_0_0j3
  · exact n1324_0_0j4
  · exact n1324_0_0j5
  · exact n1324_0_0j6
  · exact n1324_0_0j7
  · exact n1324_0_0j8
  · exact n1324_0_0j9
  · exact n1324_0_0j10
private theorem n1325_0_0j0 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_0_0v (by simp) n1325_0_0t0
private theorem n1325_0_0j1 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_0_0v (by simp) n1325_0_0t1
private theorem n1325_0_0j2 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_0_0v (by simp) n1325_0_0t2
private theorem n1325_0_0j3 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_0_0v (by simp) n1325_0_0t3
private theorem n1325_0_0j6 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes114) n1325_0_0v (fun _ => activeSpan114) n1325_0_0t6
private theorem n1325_0_0j7 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_0_0v (by simp) n1325_0_0t7
private theorem n1325_0_0j8 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_0_0v (by simp) n1325_0_0t8
private theorem n1325_0_0j9 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_0_0v (by simp) n1325_0_0t9
private theorem n1325_3_0j5 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨793459,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_3_0v (by simp) n1325_3_0t5
private theorem n1325_3_1j5 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨793459,1382400,by decide,by decide⟩ : ℚ) (⟨147,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_3_1v (by simp) n1325_3_1t5
private theorem n1325_2_0j5 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨147,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1325_3_0j5 n1325_3_1j5
private theorem n1325_2_1j5 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨147,256,by decide,by decide⟩ : ℚ) (⟨3103,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_2_1v (by simp) n1325_2_1t5
private theorem n1325_1_0j5 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨3103,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1325_2_0j5 n1325_2_1j5
private theorem n1325_1_1j5 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨3103,5400,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1325_1_1v (by simp) n1325_1_1t5
private theorem n1325_0_0j5 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1325_1_0j5 n1325_1_1j5
private theorem n1325_0_0j4 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion121.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1325_valid endpointValue1326_valid endpointPass1325_4
private theorem n1325_0_0j10 : SpanFeatureComponent (atomOwner ⟨1325,by decide⟩) 114 (⟨1549,2700,by decide,by decide⟩ : ℚ) (⟨23,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion369.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1325_valid endpointValue1326_valid endpointPass1325_10
theorem atomReplay1325 : Numerics.SpanFeatureBounds (atomOwner ⟨1325,by decide⟩) (atomSpan ⟨1325,by decide⟩) (atomLeft ⟨1325,by decide⟩) (atomRight ⟨1325,by decide⟩) := by
  have hs : atomSpan ⟨1325,by decide⟩ = 114 := by decide +kernel
  have hl : atomLeft ⟨1325,by decide⟩ = (⟨1549,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1325,by decide⟩ = (⟨23,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1325_0_0j0
  · exact n1325_0_0j1
  · exact n1325_0_0j2
  · exact n1325_0_0j3
  · exact n1325_0_0j4
  · exact n1325_0_0j5
  · exact n1325_0_0j6
  · exact n1325_0_0j7
  · exact n1325_0_0j8
  · exact n1325_0_0j9
  · exact n1325_0_0j10
private theorem n1326_0_0j0 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t0
private theorem n1326_0_0j1 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t1
private theorem n1326_0_0j2 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t2
private theorem n1326_0_0j3 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t3
private theorem n1326_0_0j5 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t5
private theorem n1326_0_0j6 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes115) n1326_0_0v (fun _ => activeSpan115) n1326_0_0t6
private theorem n1326_0_0j7 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t7
private theorem n1326_0_0j8 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t8
private theorem n1326_0_0j9 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1326_0_0v (by simp) n1326_0_0t9
private theorem n1326_0_0j4 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion122.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1326_valid endpointValue1327_valid endpointPass1326_4
private theorem n1326_0_0j10 : SpanFeatureComponent (atomOwner ⟨1326,by decide⟩) 115 (⟨23,40,by decide,by decide⟩ : ℚ) (⟨389,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion370.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1326_valid endpointValue1327_valid endpointPass1326_10
theorem atomReplay1326 : Numerics.SpanFeatureBounds (atomOwner ⟨1326,by decide⟩) (atomSpan ⟨1326,by decide⟩) (atomLeft ⟨1326,by decide⟩) (atomRight ⟨1326,by decide⟩) := by
  have hs : atomSpan ⟨1326,by decide⟩ = 115 := by decide +kernel
  have hl : atomLeft ⟨1326,by decide⟩ = (⟨23,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1326,by decide⟩ = (⟨389,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1326_0_0j0
  · exact n1326_0_0j1
  · exact n1326_0_0j2
  · exact n1326_0_0j3
  · exact n1326_0_0j4
  · exact n1326_0_0j5
  · exact n1326_0_0j6
  · exact n1326_0_0j7
  · exact n1326_0_0j8
  · exact n1326_0_0j9
  · exact n1326_0_0j10
private theorem n1327_0_0j0 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_0_0v (by simp) n1327_0_0t0
private theorem n1327_0_0j1 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_0_0v (by simp) n1327_0_0t1
private theorem n1327_0_0j2 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_0_0v (by simp) n1327_0_0t2
private theorem n1327_0_0j3 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_0_0v (by simp) n1327_0_0t3
private theorem n1327_0_0j6 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes115) n1327_0_0v (fun _ => activeSpan115) n1327_0_0t6
private theorem n1327_0_0j7 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_0_0v (by simp) n1327_0_0t7
private theorem n1327_0_0j8 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_0_0v (by simp) n1327_0_0t8
private theorem n1327_0_0j9 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_0_0v (by simp) n1327_0_0t9
private theorem n1327_3_0j5 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨29521,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_3_0v (by simp) n1327_3_0t5
private theorem n1327_3_1j5 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨29521,51200,by decide,by decide⟩ : ℚ) (⟨19937,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_3_1v (by simp) n1327_3_1t5
private theorem n1327_2_0j5 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨19937,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1327_3_0j5 n1327_3_1j5
private theorem n1327_2_1j5 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨19937,34560,by decide,by decide⟩ : ℚ) (⟨231,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_2_1v (by simp) n1327_2_1t5
private theorem n1327_1_0j5 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨231,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1327_2_0j5 n1327_2_1j5
private theorem n1327_1_1j5 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨231,400,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1327_1_1v (by simp) n1327_1_1t5
private theorem n1327_0_0j5 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1327_1_0j5 n1327_1_1j5
private theorem n1327_0_0j4 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion122.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1327_valid endpointValue1328_valid endpointPass1327_4
private theorem n1327_0_0j10 : SpanFeatureComponent (atomOwner ⟨1327,by decide⟩) 115 (⟨389,675,by decide,by decide⟩ : ℚ) (⟨125,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion370.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1327_valid endpointValue1328_valid endpointPass1327_10
theorem atomReplay1327 : Numerics.SpanFeatureBounds (atomOwner ⟨1327,by decide⟩) (atomSpan ⟨1327,by decide⟩) (atomLeft ⟨1327,by decide⟩) (atomRight ⟨1327,by decide⟩) := by
  have hs : atomSpan ⟨1327,by decide⟩ = 115 := by decide +kernel
  have hl : atomLeft ⟨1327,by decide⟩ = (⟨389,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1327,by decide⟩ = (⟨125,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1327_0_0j0
  · exact n1327_0_0j1
  · exact n1327_0_0j2
  · exact n1327_0_0j3
  · exact n1327_0_0j4
  · exact n1327_0_0j5
  · exact n1327_0_0j6
  · exact n1327_0_0j7
  · exact n1327_0_0j8
  · exact n1327_0_0j9
  · exact n1327_0_0j10
private theorem n1328_0_0j0 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_0_0v (by simp) n1328_0_0t0
private theorem n1328_0_0j1 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_0_0v (by simp) n1328_0_0t1
private theorem n1328_0_0j2 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_0_0v (by simp) n1328_0_0t2
private theorem n1328_0_0j3 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_0_0v (by simp) n1328_0_0t3
private theorem n1328_0_0j6 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes115) n1328_0_0v (fun _ => activeSpan115) n1328_0_0t6
private theorem n1328_0_0j7 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_0_0v (by simp) n1328_0_0t7
private theorem n1328_0_0j8 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_0_0v (by simp) n1328_0_0t8
private theorem n1328_0_0j9 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_0_0v (by simp) n1328_0_0t9
private theorem n1328_3_0j5 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨800371,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_3_0v (by simp) n1328_3_0t5
private theorem n1328_3_1j5 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨800371,1382400,by decide,by decide⟩ : ℚ) (⟨3707,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_3_1v (by simp) n1328_3_1t5
private theorem n1328_2_0j5 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨3707,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1328_3_0j5 n1328_3_1j5
private theorem n1328_2_1j5 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨3707,6400,by decide,by decide⟩ : ℚ) (⟨313,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_2_1v (by simp) n1328_2_1t5
private theorem n1328_1_0j5 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨313,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1328_2_0j5 n1328_2_1j5
private theorem n1328_1_1j5 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨313,540,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1328_1_1v (by simp) n1328_1_1t5
private theorem n1328_0_0j5 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1328_1_0j5 n1328_1_1j5
private theorem n1328_0_0j4 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion122.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1328_valid endpointValue1329_valid endpointPass1328_4
private theorem n1328_0_0j10 : SpanFeatureComponent (atomOwner ⟨1328,by decide⟩) 115 (⟨125,216,by decide,by decide⟩ : ℚ) (⟨29,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion370.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1328_valid endpointValue1329_valid endpointPass1328_10
theorem atomReplay1328 : Numerics.SpanFeatureBounds (atomOwner ⟨1328,by decide⟩) (atomSpan ⟨1328,by decide⟩) (atomLeft ⟨1328,by decide⟩) (atomRight ⟨1328,by decide⟩) := by
  have hs : atomSpan ⟨1328,by decide⟩ = 115 := by decide +kernel
  have hl : atomLeft ⟨1328,by decide⟩ = (⟨125,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1328,by decide⟩ = (⟨29,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1328_0_0j0
  · exact n1328_0_0j1
  · exact n1328_0_0j2
  · exact n1328_0_0j3
  · exact n1328_0_0j4
  · exact n1328_0_0j5
  · exact n1328_0_0j6
  · exact n1328_0_0j7
  · exact n1328_0_0j8
  · exact n1328_0_0j9
  · exact n1328_0_0j10
private theorem n1329_0_0j0 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_0_0v (by simp) n1329_0_0t0
private theorem n1329_0_0j1 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_0_0v (by simp) n1329_0_0t1
private theorem n1329_0_0j2 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_0_0v (by simp) n1329_0_0t2
private theorem n1329_0_0j3 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_0_0v (by simp) n1329_0_0t3
private theorem n1329_0_0j6 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes116) n1329_0_0v (fun _ => activeSpan116) n1329_0_0t6
private theorem n1329_0_0j7 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_0_0v (by simp) n1329_0_0t7
private theorem n1329_0_0j8 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_0_0v (by simp) n1329_0_0t8
private theorem n1329_0_0j9 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_0_0v (by simp) n1329_0_0t9
private theorem n1329_1_0j5 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨1567,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_1_0v (by simp) n1329_1_0t5
private theorem n1329_1_1j5 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨1567,2700,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1329_1_1v (by simp) n1329_1_1t5
private theorem n1329_0_0j5 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1329_1_0j5 n1329_1_1j5
private theorem n1329_0_0j4 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion123.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1329_valid endpointValue1330_valid endpointPass1329_4
private theorem n1329_0_0j10 : SpanFeatureComponent (atomOwner ⟨1329,by decide⟩) 116 (⟨29,50,by decide,by decide⟩ : ℚ) (⟨3139,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion371.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1329_valid endpointValue1330_valid endpointPass1329_10
theorem atomReplay1329 : Numerics.SpanFeatureBounds (atomOwner ⟨1329,by decide⟩) (atomSpan ⟨1329,by decide⟩) (atomLeft ⟨1329,by decide⟩) (atomRight ⟨1329,by decide⟩) := by
  have hs : atomSpan ⟨1329,by decide⟩ = 116 := by decide +kernel
  have hl : atomLeft ⟨1329,by decide⟩ = (⟨29,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1329,by decide⟩ = (⟨3139,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1329_0_0j0
  · exact n1329_0_0j1
  · exact n1329_0_0j2
  · exact n1329_0_0j3
  · exact n1329_0_0j4
  · exact n1329_0_0j5
  · exact n1329_0_0j6
  · exact n1329_0_0j7
  · exact n1329_0_0j8
  · exact n1329_0_0j9
  · exact n1329_0_0j10
private theorem n1330_0_0j0 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_0_0v (by simp) n1330_0_0t0
private theorem n1330_0_0j1 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_0_0v (by simp) n1330_0_0t1
private theorem n1330_0_0j2 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_0_0v (by simp) n1330_0_0t2
private theorem n1330_0_0j3 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_0_0v (by simp) n1330_0_0t3
private theorem n1330_0_0j6 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes116) n1330_0_0v (fun _ => activeSpan116) n1330_0_0t6
private theorem n1330_0_0j7 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_0_0v (by simp) n1330_0_0t7
private theorem n1330_0_0j8 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_0_0v (by simp) n1330_0_0t8
private theorem n1330_0_0j9 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_0_0v (by simp) n1330_0_0t9
private theorem n1330_2_0j5 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨29777,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_2_0v (by simp) n1330_2_0t5
private theorem n1330_2_1j5 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨29777,51200,by decide,by decide⟩ : ℚ) (⟨100549,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_2_1v (by simp) n1330_2_1t5
private theorem n1330_1_0j5 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨100549,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1330_2_0j5 n1330_2_1j5
private theorem n1330_1_1j5 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨100549,172800,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1330_1_1v (by simp) n1330_1_1t5
private theorem n1330_0_0j5 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1330_1_0j5 n1330_1_1j5
private theorem n1330_0_0j4 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion123.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1330_valid endpointValue1331_valid endpointPass1330_4
private theorem n1330_0_0j10 : SpanFeatureComponent (atomOwner ⟨1330,by decide⟩) 116 (⟨3139,5400,by decide,by decide⟩ : ℚ) (⟨233,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion371.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1330_valid endpointValue1331_valid endpointPass1330_10
theorem atomReplay1330 : Numerics.SpanFeatureBounds (atomOwner ⟨1330,by decide⟩) (atomSpan ⟨1330,by decide⟩) (atomLeft ⟨1330,by decide⟩) (atomRight ⟨1330,by decide⟩) := by
  have hs : atomSpan ⟨1330,by decide⟩ = 116 := by decide +kernel
  have hl : atomLeft ⟨1330,by decide⟩ = (⟨3139,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1330,by decide⟩ = (⟨233,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1330_0_0j0
  · exact n1330_0_0j1
  · exact n1330_0_0j2
  · exact n1330_0_0j3
  · exact n1330_0_0j4
  · exact n1330_0_0j5
  · exact n1330_0_0j6
  · exact n1330_0_0j7
  · exact n1330_0_0j8
  · exact n1330_0_0j9
  · exact n1330_0_0j10
private theorem n1331_0_0j0 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_0_0v (by simp) n1331_0_0t0
private theorem n1331_0_0j1 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_0_0v (by simp) n1331_0_0t1
private theorem n1331_0_0j2 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_0_0v (by simp) n1331_0_0t2
private theorem n1331_0_0j3 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_0_0v (by simp) n1331_0_0t3
private theorem n1331_0_0j6 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes116) n1331_0_0v (fun _ => activeSpan116) n1331_0_0t6
private theorem n1331_0_0j7 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_0_0v (by simp) n1331_0_0t7
private theorem n1331_0_0j8 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_0_0v (by simp) n1331_0_0t8
private theorem n1331_0_0j9 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_0_0v (by simp) n1331_0_0t9
private theorem n1331_2_0j5 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨805679,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_2_0v (by simp) n1331_2_0t5
private theorem n1331_2_1j5 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨805679,1382400,by decide,by decide⟩ : ℚ) (⟨100763,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_2_1v (by simp) n1331_2_1t5
private theorem n1331_1_0j5 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨100763,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1331_2_0j5 n1331_2_1j5
private theorem n1331_1_1j5 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨100763,172800,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1331_1_1v (by simp) n1331_1_1t5
private theorem n1331_0_0j5 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1331_1_0j5 n1331_1_1j5
private theorem n1331_0_0j4 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion123.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1331_valid endpointValue1332_valid endpointPass1331_4
private theorem n1331_0_0j10 : SpanFeatureComponent (atomOwner ⟨1331,by decide⟩) 116 (⟨233,400,by decide,by decide⟩ : ℚ) (⟨394,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion371.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1331_valid endpointValue1332_valid endpointPass1331_10
theorem atomReplay1331 : Numerics.SpanFeatureBounds (atomOwner ⟨1331,by decide⟩) (atomSpan ⟨1331,by decide⟩) (atomLeft ⟨1331,by decide⟩) (atomRight ⟨1331,by decide⟩) := by
  have hs : atomSpan ⟨1331,by decide⟩ = 116 := by decide +kernel
  have hl : atomLeft ⟨1331,by decide⟩ = (⟨233,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1331,by decide⟩ = (⟨394,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1331_0_0j0
  · exact n1331_0_0j1
  · exact n1331_0_0j2
  · exact n1331_0_0j3
  · exact n1331_0_0j4
  · exact n1331_0_0j5
  · exact n1331_0_0j6
  · exact n1331_0_0j7
  · exact n1331_0_0j8
  · exact n1331_0_0j9
  · exact n1331_0_0j10
private theorem n1332_0_0j0 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_0_0v (by simp) n1332_0_0t0
private theorem n1332_0_0j1 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_0_0v (by simp) n1332_0_0t1
private theorem n1332_0_0j2 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_0_0v (by simp) n1332_0_0t2
private theorem n1332_0_0j3 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_0_0v (by simp) n1332_0_0t3
private theorem n1332_0_0j6 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes116) n1332_0_0v (fun _ => activeSpan116) n1332_0_0t6
private theorem n1332_0_0j7 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_0_0v (by simp) n1332_0_0t7
private theorem n1332_0_0j8 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_0_0v (by simp) n1332_0_0t8
private theorem n1332_0_0j9 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_0_0v (by simp) n1332_0_0t9
private theorem n1332_2_0j5 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨3739,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_2_0v (by simp) n1332_2_0t5
private theorem n1332_2_1j5 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨3739,6400,by decide,by decide⟩ : ℚ) (⟨3157,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_2_1v (by simp) n1332_2_1t5
private theorem n1332_1_0j5 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨3157,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1332_2_0j5 n1332_2_1j5
private theorem n1332_1_1j5 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨3157,5400,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1332_1_1v (by simp) n1332_1_1t5
private theorem n1332_0_0j5 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1332_1_0j5 n1332_1_1j5
private theorem n1332_0_0j4 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion123.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1332_valid endpointValue1333_valid endpointPass1332_4
private theorem n1332_0_0j10 : SpanFeatureComponent (atomOwner ⟨1332,by decide⟩) 116 (⟨394,675,by decide,by decide⟩ : ℚ) (⟨117,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion371.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1332_valid endpointValue1333_valid endpointPass1332_10
theorem atomReplay1332 : Numerics.SpanFeatureBounds (atomOwner ⟨1332,by decide⟩) (atomSpan ⟨1332,by decide⟩) (atomLeft ⟨1332,by decide⟩) (atomRight ⟨1332,by decide⟩) := by
  have hs : atomSpan ⟨1332,by decide⟩ = 116 := by decide +kernel
  have hl : atomLeft ⟨1332,by decide⟩ = (⟨394,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1332,by decide⟩ = (⟨117,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1332_0_0j0
  · exact n1332_0_0j1
  · exact n1332_0_0j2
  · exact n1332_0_0j3
  · exact n1332_0_0j4
  · exact n1332_0_0j5
  · exact n1332_0_0j6
  · exact n1332_0_0j7
  · exact n1332_0_0j8
  · exact n1332_0_0j9
  · exact n1332_0_0j10
private theorem n1333_0_0j0 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_0_0v (by simp) n1333_0_0t0
private theorem n1333_0_0j1 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_0_0v (by simp) n1333_0_0t1
private theorem n1333_0_0j2 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_0_0v (by simp) n1333_0_0t2
private theorem n1333_0_0j3 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_0_0v (by simp) n1333_0_0t3
private theorem n1333_0_0j6 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes117) n1333_0_0v (fun _ => activeSpan117) n1333_0_0t6
private theorem n1333_0_0j7 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_0_0v (by simp) n1333_0_0t7
private theorem n1333_0_0j8 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_0_0v (by simp) n1333_0_0t8
private theorem n1333_0_0j9 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_0_0v (by simp) n1333_0_0t9
private theorem n1333_2_0j5 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨20221,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_2_0v (by simp) n1333_2_0t5
private theorem n1333_2_1j5 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨20221,34560,by decide,by decide⟩ : ℚ) (⟨3161,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_2_1v (by simp) n1333_2_1t5
private theorem n1333_1_0j5 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨3161,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1333_2_0j5 n1333_2_1j5
private theorem n1333_1_1j5 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨3161,5400,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1333_1_1v (by simp) n1333_1_1t5
private theorem n1333_0_0j5 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1333_1_0j5 n1333_1_1j5
private theorem n1333_0_0j4 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion124.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1333_valid endpointValue1334_valid endpointPass1333_4
private theorem n1333_0_0j10 : SpanFeatureComponent (atomOwner ⟨1333,by decide⟩) 117 (⟨117,200,by decide,by decide⟩ : ℚ) (⟨1583,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion372.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1333_valid endpointValue1334_valid endpointPass1333_10
theorem atomReplay1333 : Numerics.SpanFeatureBounds (atomOwner ⟨1333,by decide⟩) (atomSpan ⟨1333,by decide⟩) (atomLeft ⟨1333,by decide⟩) (atomRight ⟨1333,by decide⟩) := by
  have hs : atomSpan ⟨1333,by decide⟩ = 117 := by decide +kernel
  have hl : atomLeft ⟨1333,by decide⟩ = (⟨117,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1333,by decide⟩ = (⟨1583,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1333_0_0j0
  · exact n1333_0_0j1
  · exact n1333_0_0j2
  · exact n1333_0_0j3
  · exact n1333_0_0j4
  · exact n1333_0_0j5
  · exact n1333_0_0j6
  · exact n1333_0_0j7
  · exact n1333_0_0j8
  · exact n1333_0_0j9
  · exact n1333_0_0j10
private theorem n1334_0_0j0 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_0_0v (by simp) n1334_0_0t0
private theorem n1334_0_0j1 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_0_0v (by simp) n1334_0_0t1
private theorem n1334_0_0j2 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_0_0v (by simp) n1334_0_0t2
private theorem n1334_0_0j3 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_0_0v (by simp) n1334_0_0t3
private theorem n1334_0_0j6 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes117) n1334_0_0v (fun _ => activeSpan117) n1334_0_0t6
private theorem n1334_0_0j7 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_0_0v (by simp) n1334_0_0t7
private theorem n1334_0_0j8 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_0_0v (by simp) n1334_0_0t8
private theorem n1334_0_0j9 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_0_0v (by simp) n1334_0_0t9
private theorem n1334_2_0j5 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨30033,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_2_0v (by simp) n1334_2_0t5
private theorem n1334_2_1j5 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨30033,51200,by decide,by decide⟩ : ℚ) (⟨101413,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_2_1v (by simp) n1334_2_1t5
private theorem n1334_1_0j5 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨101413,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1334_2_0j5 n1334_2_1j5
private theorem n1334_1_1j5 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨101413,172800,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1334_1_1v (by simp) n1334_1_1t5
private theorem n1334_0_0j5 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1334_1_0j5 n1334_1_1j5
private theorem n1334_0_0j4 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion124.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1334_valid endpointValue1335_valid endpointPass1334_4
private theorem n1334_0_0j10 : SpanFeatureComponent (atomOwner ⟨1334,by decide⟩) 117 (⟨1583,2700,by decide,by decide⟩ : ℚ) (⟨47,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion372.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1334_valid endpointValue1335_valid endpointPass1334_10
theorem atomReplay1334 : Numerics.SpanFeatureBounds (atomOwner ⟨1334,by decide⟩) (atomSpan ⟨1334,by decide⟩) (atomLeft ⟨1334,by decide⟩) (atomRight ⟨1334,by decide⟩) := by
  have hs : atomSpan ⟨1334,by decide⟩ = 117 := by decide +kernel
  have hl : atomLeft ⟨1334,by decide⟩ = (⟨1583,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1334,by decide⟩ = (⟨47,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1334_0_0j0
  · exact n1334_0_0j1
  · exact n1334_0_0j2
  · exact n1334_0_0j3
  · exact n1334_0_0j4
  · exact n1334_0_0j5
  · exact n1334_0_0j6
  · exact n1334_0_0j7
  · exact n1334_0_0j8
  · exact n1334_0_0j9
  · exact n1334_0_0j10
private theorem n1335_0_0j0 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_0_0v (by simp) n1335_0_0t0
private theorem n1335_0_0j1 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_0_0v (by simp) n1335_0_0t1
private theorem n1335_0_0j2 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_0_0v (by simp) n1335_0_0t2
private theorem n1335_0_0j3 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_0_0v (by simp) n1335_0_0t3
private theorem n1335_0_0j6 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes117) n1335_0_0v (fun _ => activeSpan117) n1335_0_0t6
private theorem n1335_0_0j7 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_0_0v (by simp) n1335_0_0t7
private theorem n1335_0_0j8 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_0_0v (by simp) n1335_0_0t8
private theorem n1335_0_0j9 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_0_0v (by simp) n1335_0_0t9
private theorem n1335_3_0j5 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨6499007,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_3_0v (by simp) n1335_3_0t5
private theorem n1335_3_1j5 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨6499007,11059200,by decide,by decide⟩ : ℚ) (⟨812591,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_3_1v (by simp) n1335_3_1t5
private theorem n1335_2_0j5 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨812591,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1335_3_0j5 n1335_3_1j5
private theorem n1335_2_1j5 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨812591,1382400,by decide,by decide⟩ : ℚ) (⟨101627,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_2_1v (by simp) n1335_2_1t5
private theorem n1335_1_0j5 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨101627,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1335_2_0j5 n1335_2_1j5
private theorem n1335_1_1j5 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨101627,172800,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1335_1_1v (by simp) n1335_1_1t5
private theorem n1335_0_0j5 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1335_1_0j5 n1335_1_1j5
private theorem n1335_0_0j4 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion124.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1335_valid endpointValue1336_valid endpointPass1335_4
private theorem n1335_0_0j10 : SpanFeatureComponent (atomOwner ⟨1335,by decide⟩) 117 (⟨47,80,by decide,by decide⟩ : ℚ) (⟨3179,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion372.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1335_valid endpointValue1336_valid endpointPass1335_10
theorem atomReplay1335 : Numerics.SpanFeatureBounds (atomOwner ⟨1335,by decide⟩) (atomSpan ⟨1335,by decide⟩) (atomLeft ⟨1335,by decide⟩) (atomRight ⟨1335,by decide⟩) := by
  have hs : atomSpan ⟨1335,by decide⟩ = 117 := by decide +kernel
  have hl : atomLeft ⟨1335,by decide⟩ = (⟨47,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1335,by decide⟩ = (⟨3179,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1335_0_0j0
  · exact n1335_0_0j1
  · exact n1335_0_0j2
  · exact n1335_0_0j3
  · exact n1335_0_0j4
  · exact n1335_0_0j5
  · exact n1335_0_0j6
  · exact n1335_0_0j7
  · exact n1335_0_0j8
  · exact n1335_0_0j9
  · exact n1335_0_0j10
private theorem n1336_0_0j0 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_0_0v (by simp) n1336_0_0t0
private theorem n1336_0_0j1 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_0_0v (by simp) n1336_0_0t1
private theorem n1336_0_0j2 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_0_0v (by simp) n1336_0_0t2
private theorem n1336_0_0j3 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_0_0v (by simp) n1336_0_0t3
private theorem n1336_0_0j6 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes117) n1336_0_0v (fun _ => activeSpan117) n1336_0_0t6
private theorem n1336_0_0j7 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_0_0v (by simp) n1336_0_0t7
private theorem n1336_0_0j8 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_0_0v (by simp) n1336_0_0t8
private theorem n1336_0_0j9 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_0_0v (by simp) n1336_0_0t9
private theorem n1336_2_0j5 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨162839,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_2_0v (by simp) n1336_2_0t5
private theorem n1336_2_1j5 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨162839,276480,by decide,by decide⟩ : ℚ) (⟨3771,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_2_1v (by simp) n1336_2_1t5
private theorem n1336_1_0j5 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨3771,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1336_2_0j5 n1336_2_1j5
private theorem n1336_1_1j5 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3771,6400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1336_1_1v (by simp) n1336_1_1t5
private theorem n1336_0_0j5 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1336_1_0j5 n1336_1_1j5
private theorem n1336_0_0j4 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion124.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1336_valid endpointValue1337_valid endpointPass1336_4
private theorem n1336_0_0j10 : SpanFeatureComponent (atomOwner ⟨1336,by decide⟩) 117 (⟨3179,5400,by decide,by decide⟩ : ℚ) (⟨398,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion372.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1336_valid endpointValue1337_valid endpointPass1336_10
theorem atomReplay1336 : Numerics.SpanFeatureBounds (atomOwner ⟨1336,by decide⟩) (atomSpan ⟨1336,by decide⟩) (atomLeft ⟨1336,by decide⟩) (atomRight ⟨1336,by decide⟩) := by
  have hs : atomSpan ⟨1336,by decide⟩ = 117 := by decide +kernel
  have hl : atomLeft ⟨1336,by decide⟩ = (⟨3179,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1336,by decide⟩ = (⟨398,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1336_0_0j0
  · exact n1336_0_0j1
  · exact n1336_0_0j2
  · exact n1336_0_0j3
  · exact n1336_0_0j4
  · exact n1336_0_0j5
  · exact n1336_0_0j6
  · exact n1336_0_0j7
  · exact n1336_0_0j8
  · exact n1336_0_0j9
  · exact n1336_0_0j10
private theorem n1337_0_0j0 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_0_0v (by simp) n1337_0_0t0
private theorem n1337_0_0j1 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_0_0v (by simp) n1337_0_0t1
private theorem n1337_0_0j2 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_0_0v (by simp) n1337_0_0t2
private theorem n1337_0_0j3 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_0_0v (by simp) n1337_0_0t3
private theorem n1337_0_0j6 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes117) n1337_0_0v (fun _ => activeSpan117) n1337_0_0t6
private theorem n1337_0_0j7 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_0_0v (by simp) n1337_0_0t7
private theorem n1337_0_0j8 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_0_0v (by simp) n1337_0_0t8
private theorem n1337_0_0j9 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_0_0v (by simp) n1337_0_0t9
private theorem n1337_1_0j5 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨20387,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_1_0v (by simp) n1337_1_0t5
private theorem n1337_1_1j5 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨20387,34560,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1337_1_1v (by simp) n1337_1_1t5
private theorem n1337_0_0j5 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1337_1_0j5 n1337_1_1j5
private theorem n1337_0_0j4 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion124.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1337_valid endpointValue1338_valid endpointPass1337_4
private theorem n1337_0_0j10 : SpanFeatureComponent (atomOwner ⟨1337,by decide⟩) 117 (⟨398,675,by decide,by decide⟩ : ℚ) (⟨59,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion372.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1337_valid endpointValue1338_valid endpointPass1337_10
theorem atomReplay1337 : Numerics.SpanFeatureBounds (atomOwner ⟨1337,by decide⟩) (atomSpan ⟨1337,by decide⟩) (atomLeft ⟨1337,by decide⟩) (atomRight ⟨1337,by decide⟩) := by
  have hs : atomSpan ⟨1337,by decide⟩ = 117 := by decide +kernel
  have hl : atomLeft ⟨1337,by decide⟩ = (⟨398,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1337,by decide⟩ = (⟨59,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1337_0_0j0
  · exact n1337_0_0j1
  · exact n1337_0_0j2
  · exact n1337_0_0j3
  · exact n1337_0_0j4
  · exact n1337_0_0j5
  · exact n1337_0_0j6
  · exact n1337_0_0j7
  · exact n1337_0_0j8
  · exact n1337_0_0j9
  · exact n1337_0_0j10
private theorem n1338_0_0j0 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t0
private theorem n1338_0_0j1 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t1
private theorem n1338_0_0j2 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t2
private theorem n1338_0_0j3 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t3
private theorem n1338_0_0j5 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t5
private theorem n1338_0_0j6 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1338_0_0v (fun _ => activeSpan118) n1338_0_0t6
private theorem n1338_0_0j7 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t7
private theorem n1338_0_0j8 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t8
private theorem n1338_0_0j9 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1338_0_0v (by simp) n1338_0_0t9
private theorem n1338_0_0j4 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1338_valid endpointValue1339_valid endpointPass1338_4
private theorem n1338_0_0j10 : SpanFeatureComponent (atomOwner ⟨1338,by decide⟩) 118 (⟨59,100,by decide,by decide⟩ : ℚ) (⟨797,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1338_valid endpointValue1339_valid endpointPass1338_10
theorem atomReplay1338 : Numerics.SpanFeatureBounds (atomOwner ⟨1338,by decide⟩) (atomSpan ⟨1338,by decide⟩) (atomLeft ⟨1338,by decide⟩) (atomRight ⟨1338,by decide⟩) := by
  have hs : atomSpan ⟨1338,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1338,by decide⟩ = (⟨59,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1338,by decide⟩ = (⟨797,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1338_0_0j0
  · exact n1338_0_0j1
  · exact n1338_0_0j2
  · exact n1338_0_0j3
  · exact n1338_0_0j4
  · exact n1338_0_0j5
  · exact n1338_0_0j6
  · exact n1338_0_0j7
  · exact n1338_0_0j8
  · exact n1338_0_0j9
  · exact n1338_0_0j10
private theorem n1339_0_0j0 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_0_0v (by simp) n1339_0_0t0
private theorem n1339_0_0j1 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_0_0v (by simp) n1339_0_0t1
private theorem n1339_0_0j2 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_0_0v (by simp) n1339_0_0t2
private theorem n1339_0_0j3 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_0_0v (by simp) n1339_0_0t3
private theorem n1339_0_0j6 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1339_0_0v (fun _ => activeSpan118) n1339_0_0t6
private theorem n1339_0_0j7 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_0_0v (by simp) n1339_0_0t7
private theorem n1339_0_0j8 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_0_0v (by simp) n1339_0_0t8
private theorem n1339_0_0j9 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_0_0v (by simp) n1339_0_0t9
private theorem n1339_2_0j5 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨816391,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_2_0v (by simp) n1339_2_0t5
private theorem n1339_2_1j5 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨816391,1382400,by decide,by decide⟩ : ℚ) (⟨3781,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_2_1v (by simp) n1339_2_1t5
private theorem n1339_1_0j5 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3781,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1339_2_0j5 n1339_2_1j5
private theorem n1339_1_1j5 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨3781,6400,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1339_1_1v (by simp) n1339_1_1t5
private theorem n1339_0_0j5 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1339_1_0j5 n1339_1_1j5
private theorem n1339_0_0j4 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1339_valid endpointValue1340_valid endpointPass1339_4
private theorem n1339_0_0j10 : SpanFeatureComponent (atomOwner ⟨1339,by decide⟩) 118 (⟨797,1350,by decide,by decide⟩ : ℚ) (⟨3193,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1339_valid endpointValue1340_valid endpointPass1339_10
theorem atomReplay1339 : Numerics.SpanFeatureBounds (atomOwner ⟨1339,by decide⟩) (atomSpan ⟨1339,by decide⟩) (atomLeft ⟨1339,by decide⟩) (atomRight ⟨1339,by decide⟩) := by
  have hs : atomSpan ⟨1339,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1339,by decide⟩ = (⟨797,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1339,by decide⟩ = (⟨3193,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1339_0_0j0
  · exact n1339_0_0j1
  · exact n1339_0_0j2
  · exact n1339_0_0j3
  · exact n1339_0_0j4
  · exact n1339_0_0j5
  · exact n1339_0_0j6
  · exact n1339_0_0j7
  · exact n1339_0_0j8
  · exact n1339_0_0j9
  · exact n1339_0_0j10
private theorem n1340_0_0j0 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_0_0v (by simp) n1340_0_0t0
private theorem n1340_0_0j1 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_0_0v (by simp) n1340_0_0t1
private theorem n1340_0_0j2 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_0_0v (by simp) n1340_0_0t2
private theorem n1340_0_0j3 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_0_0v (by simp) n1340_0_0t3
private theorem n1340_0_0j6 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1340_0_0v (fun _ => activeSpan118) n1340_0_0t6
private theorem n1340_0_0j7 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_0_0v (by simp) n1340_0_0t7
private theorem n1340_0_0j8 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_0_0v (by simp) n1340_0_0t8
private theorem n1340_0_0j9 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_0_0v (by simp) n1340_0_0t9
private theorem n1340_1_0j5 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨30289,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_1_0v (by simp) n1340_1_0t5
private theorem n1340_1_1j5 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨30289,51200,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1340_1_1v (by simp) n1340_1_1t5
private theorem n1340_0_0j5 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1340_1_0j5 n1340_1_1j5
private theorem n1340_0_0j4 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1340_valid endpointValue1341_valid endpointPass1340_4
private theorem n1340_0_0j10 : SpanFeatureComponent (atomOwner ⟨1340,by decide⟩) 118 (⟨3193,5400,by decide,by decide⟩ : ℚ) (⟨102277,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1340_valid endpointValue1341_valid endpointPass1340_10
theorem atomReplay1340 : Numerics.SpanFeatureBounds (atomOwner ⟨1340,by decide⟩) (atomSpan ⟨1340,by decide⟩) (atomLeft ⟨1340,by decide⟩) (atomRight ⟨1340,by decide⟩) := by
  have hs : atomSpan ⟨1340,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1340,by decide⟩ = (⟨3193,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1340,by decide⟩ = (⟨102277,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1340_0_0j0
  · exact n1340_0_0j1
  · exact n1340_0_0j2
  · exact n1340_0_0j3
  · exact n1340_0_0j4
  · exact n1340_0_0j5
  · exact n1340_0_0j6
  · exact n1340_0_0j7
  · exact n1340_0_0j8
  · exact n1340_0_0j9
  · exact n1340_0_0j10
private theorem n1341_0_0j0 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_0_0v (by simp) n1341_0_0t0
private theorem n1341_0_0j1 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_0_0v (by simp) n1341_0_0t1
private theorem n1341_0_0j2 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_0_0v (by simp) n1341_0_0t2
private theorem n1341_0_0j3 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_0_0v (by simp) n1341_0_0t3
private theorem n1341_0_0j6 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1341_0_0v (fun _ => activeSpan118) n1341_0_0t6
private theorem n1341_0_0j7 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_0_0v (by simp) n1341_0_0t7
private theorem n1341_0_0j8 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_0_0v (by simp) n1341_0_0t8
private theorem n1341_0_0j9 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_0_0v (by simp) n1341_0_0t9
private theorem n1341_1_0j5 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨818641,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_1_0v (by simp) n1341_1_0t5
private theorem n1341_1_1j5 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨818641,1382400,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1341_1_1v (by simp) n1341_1_1t5
private theorem n1341_0_0j5 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1341_1_0j5 n1341_1_1j5
private theorem n1341_0_0j4 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1341_valid endpointValue1342_valid endpointPass1341_4
private theorem n1341_0_0j10 : SpanFeatureComponent (atomOwner ⟨1341,by decide⟩) 118 (⟨102277,172800,by decide,by decide⟩ : ℚ) (⟨237,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1341_valid endpointValue1342_valid endpointPass1341_10
theorem atomReplay1341 : Numerics.SpanFeatureBounds (atomOwner ⟨1341,by decide⟩) (atomSpan ⟨1341,by decide⟩) (atomLeft ⟨1341,by decide⟩) (atomRight ⟨1341,by decide⟩) := by
  have hs : atomSpan ⟨1341,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1341,by decide⟩ = (⟨102277,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1341,by decide⟩ = (⟨237,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1341_0_0j0
  · exact n1341_0_0j1
  · exact n1341_0_0j2
  · exact n1341_0_0j3
  · exact n1341_0_0j4
  · exact n1341_0_0j5
  · exact n1341_0_0j6
  · exact n1341_0_0j7
  · exact n1341_0_0j8
  · exact n1341_0_0j9
  · exact n1341_0_0j10
private theorem n1342_0_0j0 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_0_0v (by simp) n1342_0_0t0
private theorem n1342_0_0j1 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_0_0v (by simp) n1342_0_0t1
private theorem n1342_0_0j2 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_0_0v (by simp) n1342_0_0t2
private theorem n1342_0_0j3 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_0_0v (by simp) n1342_0_0t3
private theorem n1342_0_0j6 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1342_0_0v (fun _ => activeSpan118) n1342_0_0t6
private theorem n1342_0_0j7 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_0_0v (by simp) n1342_0_0t7
private theorem n1342_0_0j8 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_0_0v (by simp) n1342_0_0t8
private theorem n1342_0_0j9 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_0_0v (by simp) n1342_0_0t9
private theorem n1342_1_0j5 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨819503,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_1_0v (by simp) n1342_1_0t5
private theorem n1342_1_1j5 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨819503,1382400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1342_1_1v (by simp) n1342_1_1t5
private theorem n1342_0_0j5 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1342_1_0j5 n1342_1_1j5
private theorem n1342_0_0j4 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1342_valid endpointValue1343_valid endpointPass1342_4
private theorem n1342_0_0j10 : SpanFeatureComponent (atomOwner ⟨1342,by decide⟩) 118 (⟨237,400,by decide,by decide⟩ : ℚ) (⟨102491,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1342_valid endpointValue1343_valid endpointPass1342_10
theorem atomReplay1342 : Numerics.SpanFeatureBounds (atomOwner ⟨1342,by decide⟩) (atomSpan ⟨1342,by decide⟩) (atomLeft ⟨1342,by decide⟩) (atomRight ⟨1342,by decide⟩) := by
  have hs : atomSpan ⟨1342,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1342,by decide⟩ = (⟨237,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1342,by decide⟩ = (⟨102491,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1342_0_0j0
  · exact n1342_0_0j1
  · exact n1342_0_0j2
  · exact n1342_0_0j3
  · exact n1342_0_0j4
  · exact n1342_0_0j5
  · exact n1342_0_0j6
  · exact n1342_0_0j7
  · exact n1342_0_0j8
  · exact n1342_0_0j9
  · exact n1342_0_0j10
private theorem n1343_0_0j0 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_0_0v (by simp) n1343_0_0t0
private theorem n1343_0_0j1 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_0_0v (by simp) n1343_0_0t1
private theorem n1343_0_0j2 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_0_0v (by simp) n1343_0_0t2
private theorem n1343_0_0j3 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_0_0v (by simp) n1343_0_0t3
private theorem n1343_0_0j6 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1343_0_0v (fun _ => activeSpan118) n1343_0_0t6
private theorem n1343_0_0j7 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_0_0v (by simp) n1343_0_0t7
private theorem n1343_0_0j8 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_0_0v (by simp) n1343_0_0t8
private theorem n1343_0_0j9 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_0_0v (by simp) n1343_0_0t9
private theorem n1343_1_0j5 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨30383,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_1_0v (by simp) n1343_1_0t5
private theorem n1343_1_1j5 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨30383,51200,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1343_1_1v (by simp) n1343_1_1t5
private theorem n1343_0_0j5 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1343_1_0j5 n1343_1_1j5
private theorem n1343_0_0j4 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1343_valid endpointValue1344_valid endpointPass1343_4
private theorem n1343_0_0j10 : SpanFeatureComponent (atomOwner ⟨1343,by decide⟩) 118 (⟨102491,172800,by decide,by decide⟩ : ℚ) (⟨1603,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1343_valid endpointValue1344_valid endpointPass1343_10
theorem atomReplay1343 : Numerics.SpanFeatureBounds (atomOwner ⟨1343,by decide⟩) (atomSpan ⟨1343,by decide⟩) (atomLeft ⟨1343,by decide⟩) (atomRight ⟨1343,by decide⟩) := by
  have hs : atomSpan ⟨1343,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1343,by decide⟩ = (⟨102491,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1343,by decide⟩ = (⟨1603,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1343_0_0j0
  · exact n1343_0_0j1
  · exact n1343_0_0j2
  · exact n1343_0_0j3
  · exact n1343_0_0j4
  · exact n1343_0_0j5
  · exact n1343_0_0j6
  · exact n1343_0_0j7
  · exact n1343_0_0j8
  · exact n1343_0_0j9
  · exact n1343_0_0j10

theorem replayPart41 : CoversIndices AtomReplayed 1312 1344 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1312 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1312
  · intro h
    exact atomReplay1313
  · intro h
    exact atomReplay1314
  · intro h
    exact atomReplay1315
  · intro h
    exact atomReplay1316
  · intro h
    exact atomReplay1317
  · intro h
    exact atomReplay1318
  · intro h
    exact atomReplay1319
  · intro h
    exact atomReplay1320
  · intro h
    exact atomReplay1321
  · intro h
    exact atomReplay1322
  · intro h
    exact atomReplay1323
  · intro h
    exact atomReplay1324
  · intro h
    exact atomReplay1325
  · intro h
    exact atomReplay1326
  · intro h
    exact atomReplay1327
  · intro h
    exact atomReplay1328
  · intro h
    exact atomReplay1329
  · intro h
    exact atomReplay1330
  · intro h
    exact atomReplay1331
  · intro h
    exact atomReplay1332
  · intro h
    exact atomReplay1333
  · intro h
    exact atomReplay1334
  · intro h
    exact atomReplay1335
  · intro h
    exact atomReplay1336
  · intro h
    exact atomReplay1337
  · intro h
    exact atomReplay1338
  · intro h
    exact atomReplay1339
  · intro h
    exact atomReplay1340
  · intro h
    exact atomReplay1341
  · intro h
    exact atomReplay1342
  · intro h
    exact atomReplay1343
end Frankl.CertificateFeature
