import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part251
import Frankl.CertificateFeatureReplay.Part249
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8032_0_0j0 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t0
private theorem n8032_0_0j1 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t1
private theorem n8032_0_0j2 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t2
private theorem n8032_0_0j3 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t3
private theorem n8032_0_0j5 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t5
private theorem n8032_0_0j6 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8032_0_0v (fun _ => activeSpan133) n8032_0_0t6
private theorem n8032_0_0j7 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t7
private theorem n8032_0_0j8 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t8
private theorem n8032_0_0j9 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8032_0_0v (by simp) n8032_0_0t9
private theorem n8032_0_0j4 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8032_valid endpointValue8033_valid endpointPass8032_4
private theorem n8032_0_0j10 : SpanFeatureComponent (atomOwner ⟨8032,by decide⟩) 133 (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8032_valid endpointValue8033_valid endpointPass8032_10
theorem atomReplay8032 : Numerics.SpanFeatureBounds (atomOwner ⟨8032,by decide⟩) (atomSpan ⟨8032,by decide⟩) (atomLeft ⟨8032,by decide⟩) (atomRight ⟨8032,by decide⟩) := by
  have hs : atomSpan ⟨8032,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8032,by decide⟩ = (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8032,by decide⟩ = (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8032_0_0j0
  · exact n8032_0_0j1
  · exact n8032_0_0j2
  · exact n8032_0_0j3
  · exact n8032_0_0j4
  · exact n8032_0_0j5
  · exact n8032_0_0j6
  · exact n8032_0_0j7
  · exact n8032_0_0j8
  · exact n8032_0_0j9
  · exact n8032_0_0j10
private theorem n8033_0_0j0 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t0
private theorem n8033_0_0j1 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t1
private theorem n8033_0_0j2 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t2
private theorem n8033_0_0j3 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t3
private theorem n8033_0_0j5 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t5
private theorem n8033_0_0j6 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8033_0_0v (fun _ => activeSpan133) n8033_0_0t6
private theorem n8033_0_0j7 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t7
private theorem n8033_0_0j8 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t8
private theorem n8033_0_0j9 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8033_0_0v (by simp) n8033_0_0t9
private theorem n8033_0_0j4 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8033_valid endpointValue8034_valid endpointPass8033_4
private theorem n8033_0_0j10 : SpanFeatureComponent (atomOwner ⟨8033,by decide⟩) 133 (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8033_valid endpointValue8034_valid endpointPass8033_10
theorem atomReplay8033 : Numerics.SpanFeatureBounds (atomOwner ⟨8033,by decide⟩) (atomSpan ⟨8033,by decide⟩) (atomLeft ⟨8033,by decide⟩) (atomRight ⟨8033,by decide⟩) := by
  have hs : atomSpan ⟨8033,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8033,by decide⟩ = (⟨3768832693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8033,by decide⟩ = (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8033_0_0j0
  · exact n8033_0_0j1
  · exact n8033_0_0j2
  · exact n8033_0_0j3
  · exact n8033_0_0j4
  · exact n8033_0_0j5
  · exact n8033_0_0j6
  · exact n8033_0_0j7
  · exact n8033_0_0j8
  · exact n8033_0_0j9
  · exact n8033_0_0j10
private theorem n8034_0_0j0 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t0
private theorem n8034_0_0j1 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t1
private theorem n8034_0_0j2 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t2
private theorem n8034_0_0j3 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t3
private theorem n8034_0_0j5 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t5
private theorem n8034_0_0j6 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8034_0_0v (fun _ => activeSpan133) n8034_0_0t6
private theorem n8034_0_0j7 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t7
private theorem n8034_0_0j8 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t8
private theorem n8034_0_0j9 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8034_0_0v (by simp) n8034_0_0t9
private theorem n8034_0_0j4 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8034_valid endpointValue8035_valid endpointPass8034_4
private theorem n8034_0_0j10 : SpanFeatureComponent (atomOwner ⟨8034,by decide⟩) 133 (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) (⟨2181081,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8034_valid endpointValue8035_valid endpointPass8034_10
theorem atomReplay8034 : Numerics.SpanFeatureBounds (atomOwner ⟨8034,by decide⟩) (atomSpan ⟨8034,by decide⟩) (atomLeft ⟨8034,by decide⟩) (atomRight ⟨8034,by decide⟩) := by
  have hs : atomSpan ⟨8034,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8034,by decide⟩ = (⟨30150961993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8034,by decide⟩ = (⟨2181081,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8034_0_0j0
  · exact n8034_0_0j1
  · exact n8034_0_0j2
  · exact n8034_0_0j3
  · exact n8034_0_0j4
  · exact n8034_0_0j5
  · exact n8034_0_0j6
  · exact n8034_0_0j7
  · exact n8034_0_0j8
  · exact n8034_0_0j9
  · exact n8034_0_0j10
private theorem n8035_0_0j0 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t0
private theorem n8035_0_0j1 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t1
private theorem n8035_0_0j2 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t2
private theorem n8035_0_0j3 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t3
private theorem n8035_0_0j5 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t5
private theorem n8035_0_0j6 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8035_0_0v (fun _ => activeSpan133) n8035_0_0t6
private theorem n8035_0_0j7 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t7
private theorem n8035_0_0j8 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t8
private theorem n8035_0_0j9 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8035_0_0v (by simp) n8035_0_0t9
private theorem n8035_0_0j4 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8035_valid endpointValue8036_valid endpointPass8035_4
private theorem n8035_0_0j10 : SpanFeatureComponent (atomOwner ⟨8035,by decide⟩) 133 (⟨2181081,3276800,by decide,by decide⟩ : ℚ) (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8035_valid endpointValue8036_valid endpointPass8035_10
theorem atomReplay8035 : Numerics.SpanFeatureBounds (atomOwner ⟨8035,by decide⟩) (atomSpan ⟨8035,by decide⟩) (atomLeft ⟨8035,by decide⟩) (atomRight ⟨8035,by decide⟩) := by
  have hs : atomSpan ⟨8035,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8035,by decide⟩ = (⟨2181081,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8035,by decide⟩ = (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8035_0_0j0
  · exact n8035_0_0j1
  · exact n8035_0_0j2
  · exact n8035_0_0j3
  · exact n8035_0_0j4
  · exact n8035_0_0j5
  · exact n8035_0_0j6
  · exact n8035_0_0j7
  · exact n8035_0_0j8
  · exact n8035_0_0j9
  · exact n8035_0_0j10
private theorem n8036_0_0j0 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t0
private theorem n8036_0_0j1 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t1
private theorem n8036_0_0j2 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t2
private theorem n8036_0_0j3 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t3
private theorem n8036_0_0j5 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t5
private theorem n8036_0_0j6 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8036_0_0v (fun _ => activeSpan133) n8036_0_0t6
private theorem n8036_0_0j7 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t7
private theorem n8036_0_0j8 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t8
private theorem n8036_0_0j9 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8036_0_0v (by simp) n8036_0_0t9
private theorem n8036_0_0j4 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8036_valid endpointValue8037_valid endpointPass8036_4
private theorem n8036_0_0j10 : SpanFeatureComponent (atomOwner ⟨8036,by decide⟩) 133 (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8036_valid endpointValue8037_valid endpointPass8036_10
theorem atomReplay8036 : Numerics.SpanFeatureBounds (atomOwner ⟨8036,by decide⟩) (atomSpan ⟨8036,by decide⟩) (atomLeft ⟨8036,by decide⟩) (atomRight ⟨8036,by decide⟩) := by
  have hs : atomSpan ⟨8036,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8036,by decide⟩ = (⟨30151566791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8036,by decide⟩ = (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8036_0_0j0
  · exact n8036_0_0j1
  · exact n8036_0_0j2
  · exact n8036_0_0j3
  · exact n8036_0_0j4
  · exact n8036_0_0j5
  · exact n8036_0_0j6
  · exact n8036_0_0j7
  · exact n8036_0_0j8
  · exact n8036_0_0j9
  · exact n8036_0_0j10
private theorem n8037_0_0j0 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t0
private theorem n8037_0_0j1 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t1
private theorem n8037_0_0j2 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t2
private theorem n8037_0_0j3 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t3
private theorem n8037_0_0j5 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t5
private theorem n8037_0_0j6 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8037_0_0v (fun _ => activeSpan133) n8037_0_0t6
private theorem n8037_0_0j7 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t7
private theorem n8037_0_0j8 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t8
private theorem n8037_0_0j9 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8037_0_0v (by simp) n8037_0_0t9
private theorem n8037_0_0j4 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8037_valid endpointValue8038_valid endpointPass8037_4
private theorem n8037_0_0j10 : SpanFeatureComponent (atomOwner ⟨8037,by decide⟩) 133 (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8037_valid endpointValue8038_valid endpointPass8037_10
theorem atomReplay8037 : Numerics.SpanFeatureBounds (atomOwner ⟨8037,by decide⟩) (atomSpan ⟨8037,by decide⟩) (atomLeft ⟨8037,by decide⟩) (atomRight ⟨8037,by decide⟩) := by
  have hs : atomSpan ⟨8037,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8037,by decide⟩ = (⟨3768983891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8037,by decide⟩ = (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8037_0_0j0
  · exact n8037_0_0j1
  · exact n8037_0_0j2
  · exact n8037_0_0j3
  · exact n8037_0_0j4
  · exact n8037_0_0j5
  · exact n8037_0_0j6
  · exact n8037_0_0j7
  · exact n8037_0_0j8
  · exact n8037_0_0j9
  · exact n8037_0_0j10
private theorem n8038_0_0j0 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t0
private theorem n8038_0_0j1 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t1
private theorem n8038_0_0j2 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t2
private theorem n8038_0_0j3 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t3
private theorem n8038_0_0j5 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t5
private theorem n8038_0_0j6 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8038_0_0v (fun _ => activeSpan133) n8038_0_0t6
private theorem n8038_0_0j7 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t7
private theorem n8038_0_0j8 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t8
private theorem n8038_0_0j9 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8038_0_0v (by simp) n8038_0_0t9
private theorem n8038_0_0j4 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8038_valid endpointValue8039_valid endpointPass8038_4
private theorem n8038_0_0j10 : SpanFeatureComponent (atomOwner ⟨8038,by decide⟩) 133 (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) (⟨471132557,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8038_valid endpointValue8039_valid endpointPass8038_10
theorem atomReplay8038 : Numerics.SpanFeatureBounds (atomOwner ⟨8038,by decide⟩) (atomSpan ⟨8038,by decide⟩) (atomLeft ⟨8038,by decide⟩) (atomRight ⟨8038,by decide⟩) := by
  have hs : atomSpan ⟨8038,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8038,by decide⟩ = (⟨1116747287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8038,by decide⟩ = (⟨471132557,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8038_0_0j0
  · exact n8038_0_0j1
  · exact n8038_0_0j2
  · exact n8038_0_0j3
  · exact n8038_0_0j4
  · exact n8038_0_0j5
  · exact n8038_0_0j6
  · exact n8038_0_0j7
  · exact n8038_0_0j8
  · exact n8038_0_0j9
  · exact n8038_0_0j10
private theorem n8039_0_0j0 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t0
private theorem n8039_0_0j1 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t1
private theorem n8039_0_0j2 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t2
private theorem n8039_0_0j3 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t3
private theorem n8039_0_0j5 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t5
private theorem n8039_0_0j6 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8039_0_0v (fun _ => activeSpan133) n8039_0_0t6
private theorem n8039_0_0j7 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t7
private theorem n8039_0_0j8 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t8
private theorem n8039_0_0j9 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8039_0_0v (by simp) n8039_0_0t9
private theorem n8039_0_0j4 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8039_valid endpointValue8040_valid endpointPass8039_4
private theorem n8039_0_0j10 : SpanFeatureComponent (atomOwner ⟨8039,by decide⟩) 133 (⟨471132557,707788800,by decide,by decide⟩ : ℚ) (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8039_valid endpointValue8040_valid endpointPass8039_10
theorem atomReplay8039 : Numerics.SpanFeatureBounds (atomOwner ⟨8039,by decide⟩) (atomSpan ⟨8039,by decide⟩) (atomLeft ⟨8039,by decide⟩) (atomRight ⟨8039,by decide⟩) := by
  have hs : atomSpan ⟨8039,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8039,by decide⟩ = (⟨471132557,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8039,by decide⟩ = (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8039_0_0j0
  · exact n8039_0_0j1
  · exact n8039_0_0j2
  · exact n8039_0_0j3
  · exact n8039_0_0j4
  · exact n8039_0_0j5
  · exact n8039_0_0j6
  · exact n8039_0_0j7
  · exact n8039_0_0j8
  · exact n8039_0_0j9
  · exact n8039_0_0j10
private theorem n8040_0_0j0 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t0
private theorem n8040_0_0j1 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t1
private theorem n8040_0_0j2 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t2
private theorem n8040_0_0j3 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t3
private theorem n8040_0_0j5 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t5
private theorem n8040_0_0j6 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8040_0_0v (fun _ => activeSpan133) n8040_0_0t6
private theorem n8040_0_0j7 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t7
private theorem n8040_0_0j8 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t8
private theorem n8040_0_0j9 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8040_0_0v (by simp) n8040_0_0t9
private theorem n8040_0_0j4 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8040_valid endpointValue8041_valid endpointPass8040_4
private theorem n8040_0_0j10 : SpanFeatureComponent (atomOwner ⟨8040,by decide⟩) 133 (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) (⟨139597691,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8040_valid endpointValue8041_valid endpointPass8040_10
theorem atomReplay8040 : Numerics.SpanFeatureBounds (atomOwner ⟨8040,by decide⟩) (atomSpan ⟨8040,by decide⟩) (atomLeft ⟨8040,by decide⟩) (atomRight ⟨8040,by decide⟩) := by
  have hs : atomSpan ⟨8040,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8040,by decide⟩ = (⟨30152791819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8040,by decide⟩ = (⟨139597691,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8040_0_0j0
  · exact n8040_0_0j1
  · exact n8040_0_0j2
  · exact n8040_0_0j3
  · exact n8040_0_0j4
  · exact n8040_0_0j5
  · exact n8040_0_0j6
  · exact n8040_0_0j7
  · exact n8040_0_0j8
  · exact n8040_0_0j9
  · exact n8040_0_0j10
private theorem n8041_0_0j0 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t0
private theorem n8041_0_0j1 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t1
private theorem n8041_0_0j2 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t2
private theorem n8041_0_0j3 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t3
private theorem n8041_0_0j5 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t5
private theorem n8041_0_0j6 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8041_0_0v (fun _ => activeSpan133) n8041_0_0t6
private theorem n8041_0_0j7 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t7
private theorem n8041_0_0j8 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t8
private theorem n8041_0_0j9 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8041_0_0v (by simp) n8041_0_0t9
private theorem n8041_0_0j4 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8041_valid endpointValue8042_valid endpointPass8041_4
private theorem n8041_0_0j10 : SpanFeatureComponent (atomOwner ⟨8041,by decide⟩) 133 (⟨139597691,209715200,by decide,by decide⟩ : ℚ) (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8041_valid endpointValue8042_valid endpointPass8041_10
theorem atomReplay8041 : Numerics.SpanFeatureBounds (atomOwner ⟨8041,by decide⟩) (atomSpan ⟨8041,by decide⟩) (atomLeft ⟨8041,by decide⟩) (atomRight ⟨8041,by decide⟩) := by
  have hs : atomSpan ⟨8041,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8041,by decide⟩ = (⟨139597691,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8041,by decide⟩ = (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8041_0_0j0
  · exact n8041_0_0j1
  · exact n8041_0_0j2
  · exact n8041_0_0j3
  · exact n8041_0_0j4
  · exact n8041_0_0j5
  · exact n8041_0_0j6
  · exact n8041_0_0j7
  · exact n8041_0_0j8
  · exact n8041_0_0j9
  · exact n8041_0_0j10
private theorem n8042_0_0j0 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t0
private theorem n8042_0_0j1 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t1
private theorem n8042_0_0j2 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t2
private theorem n8042_0_0j3 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t3
private theorem n8042_0_0j5 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t5
private theorem n8042_0_0j6 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8042_0_0v (fun _ => activeSpan133) n8042_0_0t6
private theorem n8042_0_0j7 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t7
private theorem n8042_0_0j8 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t8
private theorem n8042_0_0j9 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8042_0_0v (by simp) n8042_0_0t9
private theorem n8042_0_0j4 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8042_valid endpointValue8043_valid endpointPass8042_4
private theorem n8042_0_0j10 : SpanFeatureComponent (atomOwner ⟨8042,by decide⟩) 133 (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) (⟨7361749,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8042_valid endpointValue8043_valid endpointPass8042_10
theorem atomReplay8042 : Numerics.SpanFeatureBounds (atomOwner ⟨8042,by decide⟩) (atomSpan ⟨8042,by decide⟩) (atomLeft ⟨8042,by decide⟩) (atomRight ⟨8042,by decide⟩) := by
  have hs : atomSpan ⟨8042,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8042,by decide⟩ = (⟨30153411953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8042,by decide⟩ = (⟨7361749,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8042_0_0j0
  · exact n8042_0_0j1
  · exact n8042_0_0j2
  · exact n8042_0_0j3
  · exact n8042_0_0j4
  · exact n8042_0_0j5
  · exact n8042_0_0j6
  · exact n8042_0_0j7
  · exact n8042_0_0j8
  · exact n8042_0_0j9
  · exact n8042_0_0j10
private theorem n8043_0_0j0 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t0
private theorem n8043_0_0j1 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t1
private theorem n8043_0_0j2 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t2
private theorem n8043_0_0j3 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t3
private theorem n8043_0_0j5 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t5
private theorem n8043_0_0j6 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8043_0_0v (fun _ => activeSpan133) n8043_0_0t6
private theorem n8043_0_0j7 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t7
private theorem n8043_0_0j8 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t8
private theorem n8043_0_0j9 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8043_0_0v (by simp) n8043_0_0t9
private theorem n8043_0_0j4 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8043_valid endpointValue8044_valid endpointPass8043_4
private theorem n8043_0_0j10 : SpanFeatureComponent (atomOwner ⟨8043,by decide⟩) 133 (⟨7361749,11059200,by decide,by decide⟩ : ℚ) (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8043_valid endpointValue8044_valid endpointPass8043_10
theorem atomReplay8043 : Numerics.SpanFeatureBounds (atomOwner ⟨8043,by decide⟩) (atomSpan ⟨8043,by decide⟩) (atomLeft ⟨8043,by decide⟩) (atomRight ⟨8043,by decide⟩) := by
  have hs : atomSpan ⟨8043,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8043,by decide⟩ = (⟨7361749,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8043,by decide⟩ = (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8043_0_0j0
  · exact n8043_0_0j1
  · exact n8043_0_0j2
  · exact n8043_0_0j3
  · exact n8043_0_0j4
  · exact n8043_0_0j5
  · exact n8043_0_0j6
  · exact n8043_0_0j7
  · exact n8043_0_0j8
  · exact n8043_0_0j9
  · exact n8043_0_0j10
private theorem n8044_0_0j0 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t0
private theorem n8044_0_0j1 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t1
private theorem n8044_0_0j2 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t2
private theorem n8044_0_0j3 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t3
private theorem n8044_0_0j5 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t5
private theorem n8044_0_0j6 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8044_0_0v (fun _ => activeSpan133) n8044_0_0t6
private theorem n8044_0_0j7 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t7
private theorem n8044_0_0j8 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t8
private theorem n8044_0_0j9 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8044_0_0v (by simp) n8044_0_0t9
private theorem n8044_0_0j4 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8044_valid endpointValue8045_valid endpointPass8044_4
private theorem n8044_0_0j10 : SpanFeatureComponent (atomOwner ⟨8044,by decide⟩) 133 (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8044_valid endpointValue8045_valid endpointPass8044_10
theorem atomReplay8044 : Numerics.SpanFeatureBounds (atomOwner ⟨8044,by decide⟩) (atomSpan ⟨8044,by decide⟩) (atomLeft ⟨8044,by decide⟩) (atomRight ⟨8044,by decide⟩) := by
  have hs : atomSpan ⟨8044,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8044,by decide⟩ = (⟨1116816189,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8044,by decide⟩ = (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8044_0_0j0
  · exact n8044_0_0j1
  · exact n8044_0_0j2
  · exact n8044_0_0j3
  · exact n8044_0_0j4
  · exact n8044_0_0j5
  · exact n8044_0_0j6
  · exact n8044_0_0j7
  · exact n8044_0_0j8
  · exact n8044_0_0j9
  · exact n8044_0_0j10
private theorem n8045_0_0j0 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t0
private theorem n8045_0_0j1 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t1
private theorem n8045_0_0j2 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t2
private theorem n8045_0_0j3 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t3
private theorem n8045_0_0j5 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t5
private theorem n8045_0_0j6 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8045_0_0v (fun _ => activeSpan133) n8045_0_0t6
private theorem n8045_0_0j7 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t7
private theorem n8045_0_0j8 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t8
private theorem n8045_0_0j9 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8045_0_0v (by simp) n8045_0_0t9
private theorem n8045_0_0j4 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8045_valid endpointValue8046_valid endpointPass8045_4
private theorem n8045_0_0j10 : SpanFeatureComponent (atomOwner ⟨8045,by decide⟩) 133 (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8045_valid endpointValue8046_valid endpointPass8045_10
theorem atomReplay8045 : Numerics.SpanFeatureBounds (atomOwner ⟨8045,by decide⟩) (atomSpan ⟨8045,by decide⟩) (atomLeft ⟨8045,by decide⟩) (atomRight ⟨8045,by decide⟩) := by
  have hs : atomSpan ⟨8045,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8045,by decide⟩ = (⟨3769293943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8045,by decide⟩ = (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8045_0_0j0
  · exact n8045_0_0j1
  · exact n8045_0_0j2
  · exact n8045_0_0j3
  · exact n8045_0_0j4
  · exact n8045_0_0j5
  · exact n8045_0_0j6
  · exact n8045_0_0j7
  · exact n8045_0_0j8
  · exact n8045_0_0j9
  · exact n8045_0_0j10
private theorem n8046_0_0j0 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t0
private theorem n8046_0_0j1 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t1
private theorem n8046_0_0j2 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t2
private theorem n8046_0_0j3 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t3
private theorem n8046_0_0j5 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t5
private theorem n8046_0_0j6 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8046_0_0v (fun _ => activeSpan133) n8046_0_0t6
private theorem n8046_0_0j7 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t7
private theorem n8046_0_0j8 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t8
private theorem n8046_0_0j9 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8046_0_0v (by simp) n8046_0_0t9
private theorem n8046_0_0j4 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8046_valid endpointValue8047_valid endpointPass8046_4
private theorem n8046_0_0j10 : SpanFeatureComponent (atomOwner ⟨8046,by decide⟩) 133 (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) (⟨17450801,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8046_valid endpointValue8047_valid endpointPass8046_10
theorem atomReplay8046 : Numerics.SpanFeatureBounds (atomOwner ⟨8046,by decide⟩) (atomSpan ⟨8046,by decide⟩) (atomLeft ⟨8046,by decide⟩) (atomRight ⟨8046,by decide⟩) := by
  have hs : atomSpan ⟨8046,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8046,by decide⟩ = (⟨30154667221,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8046,by decide⟩ = (⟨17450801,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8046_0_0j0
  · exact n8046_0_0j1
  · exact n8046_0_0j2
  · exact n8046_0_0j3
  · exact n8046_0_0j4
  · exact n8046_0_0j5
  · exact n8046_0_0j6
  · exact n8046_0_0j7
  · exact n8046_0_0j8
  · exact n8046_0_0j9
  · exact n8046_0_0j10
private theorem n8047_0_0j0 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t0
private theorem n8047_0_0j1 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t1
private theorem n8047_0_0j2 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t2
private theorem n8047_0_0j3 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t3
private theorem n8047_0_0j5 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t5
private theorem n8047_0_0j6 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8047_0_0v (fun _ => activeSpan133) n8047_0_0t6
private theorem n8047_0_0j7 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t7
private theorem n8047_0_0j8 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t8
private theorem n8047_0_0j9 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8047_0_0v (by simp) n8047_0_0t9
private theorem n8047_0_0j4 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8047_valid endpointValue8048_valid endpointPass8047_4
private theorem n8047_0_0j10 : SpanFeatureComponent (atomOwner ⟨8047,by decide⟩) 133 (⟨17450801,26214400,by decide,by decide⟩ : ℚ) (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8047_valid endpointValue8048_valid endpointPass8047_10
theorem atomReplay8047 : Numerics.SpanFeatureBounds (atomOwner ⟨8047,by decide⟩) (atomSpan ⟨8047,by decide⟩) (atomLeft ⟨8047,by decide⟩) (atomRight ⟨8047,by decide⟩) := by
  have hs : atomSpan ⟨8047,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8047,by decide⟩ = (⟨17450801,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8047,by decide⟩ = (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8047_0_0j0
  · exact n8047_0_0j1
  · exact n8047_0_0j2
  · exact n8047_0_0j3
  · exact n8047_0_0j4
  · exact n8047_0_0j5
  · exact n8047_0_0j6
  · exact n8047_0_0j7
  · exact n8047_0_0j8
  · exact n8047_0_0j9
  · exact n8047_0_0j10
private theorem n8048_0_0j0 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t0
private theorem n8048_0_0j1 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t1
private theorem n8048_0_0j2 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t2
private theorem n8048_0_0j3 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t3
private theorem n8048_0_0j5 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t5
private theorem n8048_0_0j6 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8048_0_0v (fun _ => activeSpan133) n8048_0_0t6
private theorem n8048_0_0j7 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t7
private theorem n8048_0_0j8 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t8
private theorem n8048_0_0j9 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8048_0_0v (by simp) n8048_0_0t9
private theorem n8048_0_0j4 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8048_valid endpointValue8049_valid endpointPass8048_4
private theorem n8048_0_0j10 : SpanFeatureComponent (atomOwner ⟨8048,by decide⟩) 133 (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8048_valid endpointValue8049_valid endpointPass8048_10
theorem atomReplay8048 : Numerics.SpanFeatureBounds (atomOwner ⟨8048,by decide⟩) (atomSpan ⟨8048,by decide⟩) (atomLeft ⟨8048,by decide⟩) (atomRight ⟨8048,by decide⟩) := by
  have hs : atomSpan ⟨8048,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8048,by decide⟩ = (⟨30155302259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8048,by decide⟩ = (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8048_0_0j0
  · exact n8048_0_0j1
  · exact n8048_0_0j2
  · exact n8048_0_0j3
  · exact n8048_0_0j4
  · exact n8048_0_0j5
  · exact n8048_0_0j6
  · exact n8048_0_0j7
  · exact n8048_0_0j8
  · exact n8048_0_0j9
  · exact n8048_0_0j10
private theorem n8049_0_0j0 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t0
private theorem n8049_0_0j1 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t1
private theorem n8049_0_0j2 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t2
private theorem n8049_0_0j3 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t3
private theorem n8049_0_0j5 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t5
private theorem n8049_0_0j6 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8049_0_0v (fun _ => activeSpan133) n8049_0_0t6
private theorem n8049_0_0j7 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t7
private theorem n8049_0_0j8 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t8
private theorem n8049_0_0j9 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8049_0_0v (by simp) n8049_0_0t9
private theorem n8049_0_0j4 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8049_valid endpointValue8050_valid endpointPass8049_4
private theorem n8049_0_0j10 : SpanFeatureComponent (atomOwner ⟨8049,by decide⟩) 133 (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8049_valid endpointValue8050_valid endpointPass8049_10
theorem atomReplay8049 : Numerics.SpanFeatureBounds (atomOwner ⟨8049,by decide⟩) (atomSpan ⟨8049,by decide⟩) (atomLeft ⟨8049,by decide⟩) (atomRight ⟨8049,by decide⟩) := by
  have hs : atomSpan ⟨8049,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8049,by decide⟩ = (⟨3769452701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8049,by decide⟩ = (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8049_0_0j0
  · exact n8049_0_0j1
  · exact n8049_0_0j2
  · exact n8049_0_0j3
  · exact n8049_0_0j4
  · exact n8049_0_0j5
  · exact n8049_0_0j6
  · exact n8049_0_0j7
  · exact n8049_0_0j8
  · exact n8049_0_0j9
  · exact n8049_0_0j10
private theorem n8050_0_0j0 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t0
private theorem n8050_0_0j1 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t1
private theorem n8050_0_0j2 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t2
private theorem n8050_0_0j3 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t3
private theorem n8050_0_0j5 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t5
private theorem n8050_0_0j6 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8050_0_0v (fun _ => activeSpan133) n8050_0_0t6
private theorem n8050_0_0j7 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t7
private theorem n8050_0_0j8 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t8
private theorem n8050_0_0j9 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8050_0_0v (by simp) n8050_0_0t9
private theorem n8050_0_0j4 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8050_valid endpointValue8051_valid endpointPass8050_4
private theorem n8050_0_0j10 : SpanFeatureComponent (atomOwner ⟨8050,by decide⟩) 133 (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) (⟨58898953,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8050_valid endpointValue8051_valid endpointPass8050_10
theorem atomReplay8050 : Numerics.SpanFeatureBounds (atomOwner ⟨8050,by decide⟩) (atomSpan ⟨8050,by decide⟩) (atomLeft ⟨8050,by decide⟩) (atomRight ⟨8050,by decide⟩) := by
  have hs : atomSpan ⟨8050,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8050,by decide⟩ = (⟨1116886747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8050,by decide⟩ = (⟨58898953,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8050_0_0j0
  · exact n8050_0_0j1
  · exact n8050_0_0j2
  · exact n8050_0_0j3
  · exact n8050_0_0j4
  · exact n8050_0_0j5
  · exact n8050_0_0j6
  · exact n8050_0_0j7
  · exact n8050_0_0j8
  · exact n8050_0_0j9
  · exact n8050_0_0j10
private theorem n8051_0_0j0 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t0
private theorem n8051_0_0j1 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t1
private theorem n8051_0_0j2 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t2
private theorem n8051_0_0j3 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t3
private theorem n8051_0_0j5 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t5
private theorem n8051_0_0j6 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8051_0_0v (fun _ => activeSpan133) n8051_0_0t6
private theorem n8051_0_0j7 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t7
private theorem n8051_0_0j8 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t8
private theorem n8051_0_0j9 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8051_0_0v (by simp) n8051_0_0t9
private theorem n8051_0_0j4 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8051_valid endpointValue8052_valid endpointPass8051_4
private theorem n8051_0_0j10 : SpanFeatureComponent (atomOwner ⟨8051,by decide⟩) 133 (⟨58898953,88473600,by decide,by decide⟩ : ℚ) (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8051_valid endpointValue8052_valid endpointPass8051_10
theorem atomReplay8051 : Numerics.SpanFeatureBounds (atomOwner ⟨8051,by decide⟩) (atomSpan ⟨8051,by decide⟩) (atomLeft ⟨8051,by decide⟩) (atomRight ⟨8051,by decide⟩) := by
  have hs : atomSpan ⟨8051,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8051,by decide⟩ = (⟨58898953,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8051,by decide⟩ = (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8051_0_0j0
  · exact n8051_0_0j1
  · exact n8051_0_0j2
  · exact n8051_0_0j3
  · exact n8051_0_0j4
  · exact n8051_0_0j5
  · exact n8051_0_0j6
  · exact n8051_0_0j7
  · exact n8051_0_0j8
  · exact n8051_0_0j9
  · exact n8051_0_0j10
private theorem n8052_0_0j0 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t0
private theorem n8052_0_0j1 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t1
private theorem n8052_0_0j2 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t2
private theorem n8052_0_0j3 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t3
private theorem n8052_0_0j5 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t5
private theorem n8052_0_0j6 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8052_0_0v (fun _ => activeSpan133) n8052_0_0t6
private theorem n8052_0_0j7 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t7
private theorem n8052_0_0j8 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t8
private theorem n8052_0_0j9 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8052_0_0v (by simp) n8052_0_0t9
private theorem n8052_0_0j4 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8052_valid endpointValue8053_valid endpointPass8052_4
private theorem n8052_0_0j10 : SpanFeatureComponent (atomOwner ⟨8052,by decide⟩) 133 (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) (⟨139615329,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8052_valid endpointValue8053_valid endpointPass8052_10
theorem atomReplay8052 : Numerics.SpanFeatureBounds (atomOwner ⟨8052,by decide⟩) (atomSpan ⟨8052,by decide⟩) (atomLeft ⟨8052,by decide⟩) (atomRight ⟨8052,by decide⟩) := by
  have hs : atomSpan ⟨8052,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8052,by decide⟩ = (⟨30156586903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8052,by decide⟩ = (⟨139615329,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8052_0_0j0
  · exact n8052_0_0j1
  · exact n8052_0_0j2
  · exact n8052_0_0j3
  · exact n8052_0_0j4
  · exact n8052_0_0j5
  · exact n8052_0_0j6
  · exact n8052_0_0j7
  · exact n8052_0_0j8
  · exact n8052_0_0j9
  · exact n8052_0_0j10
private theorem n8053_0_0j0 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t0
private theorem n8053_0_0j1 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t1
private theorem n8053_0_0j2 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t2
private theorem n8053_0_0j3 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t3
private theorem n8053_0_0j5 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t5
private theorem n8053_0_0j6 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8053_0_0v (fun _ => activeSpan133) n8053_0_0t6
private theorem n8053_0_0j7 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t7
private theorem n8053_0_0j8 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t8
private theorem n8053_0_0j9 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8053_0_0v (by simp) n8053_0_0t9
private theorem n8053_0_0j4 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8053_valid endpointValue8054_valid endpointPass8053_4
private theorem n8053_0_0j10 : SpanFeatureComponent (atomOwner ⟨8053,by decide⟩) 133 (⟨139615329,209715200,by decide,by decide⟩ : ℚ) (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8053_valid endpointValue8054_valid endpointPass8053_10
theorem atomReplay8053 : Numerics.SpanFeatureBounds (atomOwner ⟨8053,by decide⟩) (atomSpan ⟨8053,by decide⟩) (atomLeft ⟨8053,by decide⟩) (atomRight ⟨8053,by decide⟩) := by
  have hs : atomSpan ⟨8053,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8053,by decide⟩ = (⟨139615329,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8053,by decide⟩ = (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8053_0_0j0
  · exact n8053_0_0j1
  · exact n8053_0_0j2
  · exact n8053_0_0j3
  · exact n8053_0_0j4
  · exact n8053_0_0j5
  · exact n8053_0_0j6
  · exact n8053_0_0j7
  · exact n8053_0_0j8
  · exact n8053_0_0j9
  · exact n8053_0_0j10
private theorem n8054_0_0j0 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t0
private theorem n8054_0_0j1 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t1
private theorem n8054_0_0j2 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t2
private theorem n8054_0_0j3 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t3
private theorem n8054_0_0j5 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t5
private theorem n8054_0_0j6 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8054_0_0v (fun _ => activeSpan133) n8054_0_0t6
private theorem n8054_0_0j7 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t7
private theorem n8054_0_0j8 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t8
private theorem n8054_0_0j9 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8054_0_0v (by simp) n8054_0_0t9
private theorem n8054_0_0j4 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8054_valid endpointValue8055_valid endpointPass8054_4
private theorem n8054_0_0j10 : SpanFeatureComponent (atomOwner ⟨8054,by decide⟩) 133 (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) (⟨471211921,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8054_valid endpointValue8055_valid endpointPass8054_10
theorem atomReplay8054 : Numerics.SpanFeatureBounds (atomOwner ⟨8054,by decide⟩) (atomSpan ⟨8054,by decide⟩) (atomLeft ⟨8054,by decide⟩) (atomRight ⟨8054,by decide⟩) := by
  have hs : atomSpan ⟨8054,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8054,by decide⟩ = (⟨30157236413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8054,by decide⟩ = (⟨471211921,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8054_0_0j0
  · exact n8054_0_0j1
  · exact n8054_0_0j2
  · exact n8054_0_0j3
  · exact n8054_0_0j4
  · exact n8054_0_0j5
  · exact n8054_0_0j6
  · exact n8054_0_0j7
  · exact n8054_0_0j8
  · exact n8054_0_0j9
  · exact n8054_0_0j10
private theorem n8055_0_0j0 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t0
private theorem n8055_0_0j1 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t1
private theorem n8055_0_0j2 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t2
private theorem n8055_0_0j3 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t3
private theorem n8055_0_0j5 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t5
private theorem n8055_0_0j6 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8055_0_0v (fun _ => activeSpan133) n8055_0_0t6
private theorem n8055_0_0j7 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t7
private theorem n8055_0_0j8 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t8
private theorem n8055_0_0j9 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8055_0_0v (by simp) n8055_0_0t9
private theorem n8055_0_0j4 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8055_valid endpointValue8056_valid endpointPass8055_4
private theorem n8055_0_0j10 : SpanFeatureComponent (atomOwner ⟨8055,by decide⟩) 133 (⟨471211921,707788800,by decide,by decide⟩ : ℚ) (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8055_valid endpointValue8056_valid endpointPass8055_10
theorem atomReplay8055 : Numerics.SpanFeatureBounds (atomOwner ⟨8055,by decide⟩) (atomSpan ⟨8055,by decide⟩) (atomLeft ⟨8055,by decide⟩) (atomRight ⟨8055,by decide⟩) := by
  have hs : atomSpan ⟨8055,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8055,by decide⟩ = (⟨471211921,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8055,by decide⟩ = (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8055_0_0j0
  · exact n8055_0_0j1
  · exact n8055_0_0j2
  · exact n8055_0_0j3
  · exact n8055_0_0j4
  · exact n8055_0_0j5
  · exact n8055_0_0j6
  · exact n8055_0_0j7
  · exact n8055_0_0j8
  · exact n8055_0_0j9
  · exact n8055_0_0j10
private theorem n8056_0_0j0 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t0
private theorem n8056_0_0j1 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t1
private theorem n8056_0_0j2 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t2
private theorem n8056_0_0j3 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t3
private theorem n8056_0_0j5 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t5
private theorem n8056_0_0j6 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8056_0_0v (fun _ => activeSpan133) n8056_0_0t6
private theorem n8056_0_0j7 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t7
private theorem n8056_0_0j8 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t8
private theorem n8056_0_0j9 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8056_0_0v (by simp) n8056_0_0t9
private theorem n8056_0_0j4 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8056_valid endpointValue8057_valid endpointPass8056_4
private theorem n8056_0_0j10 : SpanFeatureComponent (atomOwner ⟨8056,by decide⟩) 133 (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8056_valid endpointValue8057_valid endpointPass8056_10
theorem atomReplay8056 : Numerics.SpanFeatureBounds (atomOwner ⟨8056,by decide⟩) (atomSpan ⟨8056,by decide⟩) (atomLeft ⟨8056,by decide⟩) (atomRight ⟨8056,by decide⟩) := by
  have hs : atomSpan ⟨8056,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8056,by decide⟩ = (⟨1116958913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8056,by decide⟩ = (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8056_0_0j0
  · exact n8056_0_0j1
  · exact n8056_0_0j2
  · exact n8056_0_0j3
  · exact n8056_0_0j4
  · exact n8056_0_0j5
  · exact n8056_0_0j6
  · exact n8056_0_0j7
  · exact n8056_0_0j8
  · exact n8056_0_0j9
  · exact n8056_0_0j10
private theorem n8057_0_0j0 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t0
private theorem n8057_0_0j1 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t1
private theorem n8057_0_0j2 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t2
private theorem n8057_0_0j3 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t3
private theorem n8057_0_0j5 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t5
private theorem n8057_0_0j6 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8057_0_0v (fun _ => activeSpan133) n8057_0_0t6
private theorem n8057_0_0j7 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t7
private theorem n8057_0_0j8 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t8
private theorem n8057_0_0j9 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8057_0_0v (by simp) n8057_0_0t9
private theorem n8057_0_0j4 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8057_valid endpointValue8058_valid endpointPass8057_4
private theorem n8057_0_0j10 : SpanFeatureComponent (atomOwner ⟨8057,by decide⟩) 133 (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8057_valid endpointValue8058_valid endpointPass8057_10
theorem atomReplay8057 : Numerics.SpanFeatureBounds (atomOwner ⟨8057,by decide⟩) (atomSpan ⟨8057,by decide⟩) (atomLeft ⟨8057,by decide⟩) (atomRight ⟨8057,by decide⟩) := by
  have hs : atomSpan ⟨8057,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8057,by decide⟩ = (⟨3769777441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8057,by decide⟩ = (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8057_0_0j0
  · exact n8057_0_0j1
  · exact n8057_0_0j2
  · exact n8057_0_0j3
  · exact n8057_0_0j4
  · exact n8057_0_0j5
  · exact n8057_0_0j6
  · exact n8057_0_0j7
  · exact n8057_0_0j8
  · exact n8057_0_0j9
  · exact n8057_0_0j10
private theorem n8058_0_0j0 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t0
private theorem n8058_0_0j1 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t1
private theorem n8058_0_0j2 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t2
private theorem n8058_0_0j3 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t3
private theorem n8058_0_0j5 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t5
private theorem n8058_0_0j6 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8058_0_0v (fun _ => activeSpan133) n8058_0_0t6
private theorem n8058_0_0j7 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t7
private theorem n8058_0_0j8 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t8
private theorem n8058_0_0j9 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8058_0_0v (by simp) n8058_0_0t9
private theorem n8058_0_0j4 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8058_valid endpointValue8059_valid endpointPass8058_4
private theorem n8058_0_0j10 : SpanFeatureComponent (atomOwner ⟨8058,by decide⟩) 133 (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) (⟨4261,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8058_valid endpointValue8059_valid endpointPass8058_10
theorem atomReplay8058 : Numerics.SpanFeatureBounds (atomOwner ⟨8058,by decide⟩) (atomSpan ⟨8058,by decide⟩) (atomLeft ⟨8058,by decide⟩) (atomRight ⟨8058,by decide⟩) := by
  have hs : atomSpan ⟨8058,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8058,by decide⟩ = (⟨30158549569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8058,by decide⟩ = (⟨4261,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8058_0_0j0
  · exact n8058_0_0j1
  · exact n8058_0_0j2
  · exact n8058_0_0j3
  · exact n8058_0_0j4
  · exact n8058_0_0j5
  · exact n8058_0_0j6
  · exact n8058_0_0j7
  · exact n8058_0_0j8
  · exact n8058_0_0j9
  · exact n8058_0_0j10
private theorem n8059_0_0j0 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t0
private theorem n8059_0_0j1 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t1
private theorem n8059_0_0j2 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t2
private theorem n8059_0_0j3 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t3
private theorem n8059_0_0j5 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t5
private theorem n8059_0_0j6 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8059_0_0v (fun _ => activeSpan133) n8059_0_0t6
private theorem n8059_0_0j7 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t7
private theorem n8059_0_0j8 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t8
private theorem n8059_0_0j9 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8059_0_0v (by simp) n8059_0_0t9
private theorem n8059_0_0j4 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8059_valid endpointValue8060_valid endpointPass8059_4
private theorem n8059_0_0j10 : SpanFeatureComponent (atomOwner ⟨8059,by decide⟩) 133 (⟨4261,6400,by decide,by decide⟩ : ℚ) (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8059_valid endpointValue8060_valid endpointPass8059_10
theorem atomReplay8059 : Numerics.SpanFeatureBounds (atomOwner ⟨8059,by decide⟩) (atomSpan ⟨8059,by decide⟩) (atomLeft ⟨8059,by decide⟩) (atomRight ⟨8059,by decide⟩) := by
  have hs : atomSpan ⟨8059,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8059,by decide⟩ = (⟨4261,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8059,by decide⟩ = (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8059_0_0j0
  · exact n8059_0_0j1
  · exact n8059_0_0j2
  · exact n8059_0_0j3
  · exact n8059_0_0j4
  · exact n8059_0_0j5
  · exact n8059_0_0j6
  · exact n8059_0_0j7
  · exact n8059_0_0j8
  · exact n8059_0_0j9
  · exact n8059_0_0j10
private theorem n8060_0_0j0 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t0
private theorem n8060_0_0j1 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t1
private theorem n8060_0_0j2 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t2
private theorem n8060_0_0j3 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t3
private theorem n8060_0_0j5 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t5
private theorem n8060_0_0j6 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8060_0_0v (fun _ => activeSpan133) n8060_0_0t6
private theorem n8060_0_0j7 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t7
private theorem n8060_0_0j8 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t8
private theorem n8060_0_0j9 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8060_0_0v (by simp) n8060_0_0t9
private theorem n8060_0_0j4 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8060_valid endpointValue8061_valid endpointPass8060_4
private theorem n8060_0_0j10 : SpanFeatureComponent (atomOwner ⟨8060,by decide⟩) 133 (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8060_valid endpointValue8061_valid endpointPass8060_10
theorem atomReplay8060 : Numerics.SpanFeatureBounds (atomOwner ⟨8060,by decide⟩) (atomSpan ⟨8060,by decide⟩) (atomLeft ⟨8060,by decide⟩) (atomRight ⟨8060,by decide⟩) := by
  have hs : atomSpan ⟨8060,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8060,by decide⟩ = (⟨30159213119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8060,by decide⟩ = (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8060_0_0j0
  · exact n8060_0_0j1
  · exact n8060_0_0j2
  · exact n8060_0_0j3
  · exact n8060_0_0j4
  · exact n8060_0_0j5
  · exact n8060_0_0j6
  · exact n8060_0_0j7
  · exact n8060_0_0j8
  · exact n8060_0_0j9
  · exact n8060_0_0j10
private theorem n8061_0_0j0 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t0
private theorem n8061_0_0j1 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t1
private theorem n8061_0_0j2 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t2
private theorem n8061_0_0j3 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t3
private theorem n8061_0_0j5 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t5
private theorem n8061_0_0j6 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8061_0_0v (fun _ => activeSpan133) n8061_0_0t6
private theorem n8061_0_0j7 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t7
private theorem n8061_0_0j8 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t8
private theorem n8061_0_0j9 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8061_0_0v (by simp) n8061_0_0t9
private theorem n8061_0_0j4 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8061_valid endpointValue8062_valid endpointPass8061_4
private theorem n8061_0_0j10 : SpanFeatureComponent (atomOwner ⟨8061,by decide⟩) 133 (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8061_valid endpointValue8062_valid endpointPass8061_10
theorem atomReplay8061 : Numerics.SpanFeatureBounds (atomOwner ⟨8061,by decide⟩) (atomSpan ⟨8061,by decide⟩) (atomLeft ⟨8061,by decide⟩) (atomRight ⟨8061,by decide⟩) := by
  have hs : atomSpan ⟨8061,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8061,by decide⟩ = (⟨3769943327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8061,by decide⟩ = (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8061_0_0j0
  · exact n8061_0_0j1
  · exact n8061_0_0j2
  · exact n8061_0_0j3
  · exact n8061_0_0j4
  · exact n8061_0_0j5
  · exact n8061_0_0j6
  · exact n8061_0_0j7
  · exact n8061_0_0j8
  · exact n8061_0_0j9
  · exact n8061_0_0j10
private theorem n8062_0_0j0 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t0
private theorem n8062_0_0j1 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t1
private theorem n8062_0_0j2 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t2
private theorem n8062_0_0j3 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t3
private theorem n8062_0_0j5 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t5
private theorem n8062_0_0j6 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8062_0_0v (fun _ => activeSpan133) n8062_0_0t6
private theorem n8062_0_0j7 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t7
private theorem n8062_0_0j8 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t8
private theorem n8062_0_0j9 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8062_0_0v (by simp) n8062_0_0t9
private theorem n8062_0_0j4 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8062_valid endpointValue8063_valid endpointPass8062_4
private theorem n8062_0_0j10 : SpanFeatureComponent (atomOwner ⟨8062,by decide⟩) 133 (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) (⟨471253391,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8062_valid endpointValue8063_valid endpointPass8062_10
theorem atomReplay8062 : Numerics.SpanFeatureBounds (atomOwner ⟨8062,by decide⟩) (atomSpan ⟨8062,by decide⟩) (atomLeft ⟨8062,by decide⟩) (atomRight ⟨8062,by decide⟩) := by
  have hs : atomSpan ⟨8062,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8062,by decide⟩ = (⟨1117032639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8062,by decide⟩ = (⟨471253391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8062_0_0j0
  · exact n8062_0_0j1
  · exact n8062_0_0j2
  · exact n8062_0_0j3
  · exact n8062_0_0j4
  · exact n8062_0_0j5
  · exact n8062_0_0j6
  · exact n8062_0_0j7
  · exact n8062_0_0j8
  · exact n8062_0_0j9
  · exact n8062_0_0j10
private theorem n8063_0_0j0 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t0
private theorem n8063_0_0j1 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t1
private theorem n8063_0_0j2 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t2
private theorem n8063_0_0j3 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t3
private theorem n8063_0_0j5 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t5
private theorem n8063_0_0j6 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8063_0_0v (fun _ => activeSpan133) n8063_0_0t6
private theorem n8063_0_0j7 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t7
private theorem n8063_0_0j8 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t8
private theorem n8063_0_0j9 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8063_0_0v (by simp) n8063_0_0t9
private theorem n8063_0_0j4 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8063_valid endpointValue8064_valid endpointPass8063_4
private theorem n8063_0_0j10 : SpanFeatureComponent (atomOwner ⟨8063,by decide⟩) 133 (⟨471253391,707788800,by decide,by decide⟩ : ℚ) (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8063_valid endpointValue8064_valid endpointPass8063_10
theorem atomReplay8063 : Numerics.SpanFeatureBounds (atomOwner ⟨8063,by decide⟩) (atomSpan ⟨8063,by decide⟩) (atomLeft ⟨8063,by decide⟩) (atomRight ⟨8063,by decide⟩) := by
  have hs : atomSpan ⟨8063,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8063,by decide⟩ = (⟨471253391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8063,by decide⟩ = (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8063_0_0j0
  · exact n8063_0_0j1
  · exact n8063_0_0j2
  · exact n8063_0_0j3
  · exact n8063_0_0j4
  · exact n8063_0_0j5
  · exact n8063_0_0j6
  · exact n8063_0_0j7
  · exact n8063_0_0j8
  · exact n8063_0_0j9
  · exact n8063_0_0j10

theorem replayPart251 : CoversIndices AtomReplayed 8032 8064 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8032 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8032
  · intro h
    exact atomReplay8033
  · intro h
    exact atomReplay8034
  · intro h
    exact atomReplay8035
  · intro h
    exact atomReplay8036
  · intro h
    exact atomReplay8037
  · intro h
    exact atomReplay8038
  · intro h
    exact atomReplay8039
  · intro h
    exact atomReplay8040
  · intro h
    exact atomReplay8041
  · intro h
    exact atomReplay8042
  · intro h
    exact atomReplay8043
  · intro h
    exact atomReplay8044
  · intro h
    exact atomReplay8045
  · intro h
    exact atomReplay8046
  · intro h
    exact atomReplay8047
  · intro h
    exact atomReplay8048
  · intro h
    exact atomReplay8049
  · intro h
    exact atomReplay8050
  · intro h
    exact atomReplay8051
  · intro h
    exact atomReplay8052
  · intro h
    exact atomReplay8053
  · intro h
    exact atomReplay8054
  · intro h
    exact atomReplay8055
  · intro h
    exact atomReplay8056
  · intro h
    exact atomReplay8057
  · intro h
    exact atomReplay8058
  · intro h
    exact atomReplay8059
  · intro h
    exact atomReplay8060
  · intro h
    exact atomReplay8061
  · intro h
    exact atomReplay8062
  · intro h
    exact atomReplay8063
end Frankl.CertificateFeature
