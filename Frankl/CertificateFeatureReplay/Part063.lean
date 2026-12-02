import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part063
import Frankl.CertificateFeatureReplay.Part061
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2016_0_0j0 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t0
private theorem n2016_0_0j1 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t1
private theorem n2016_0_0j2 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t2
private theorem n2016_0_0j3 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t3
private theorem n2016_0_0j5 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t5
private theorem n2016_0_0j6 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2016_0_0v (fun _ => activeSpan123) n2016_0_0t6
private theorem n2016_0_0j7 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t7
private theorem n2016_0_0j8 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t8
private theorem n2016_0_0j9 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2016_0_0v (by simp) n2016_0_0t9
private theorem n2016_0_0j4 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2016_valid endpointValue2017_valid endpointPass2016_4
private theorem n2016_0_0j10 : SpanFeatureComponent (atomOwner ⟨2016,by decide⟩) 123 (⟨435822481,707788800,by decide,by decide⟩ : ℚ) (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2016_valid endpointValue2017_valid endpointPass2016_10
theorem atomReplay2016 : Numerics.SpanFeatureBounds (atomOwner ⟨2016,by decide⟩) (atomSpan ⟨2016,by decide⟩) (atomLeft ⟨2016,by decide⟩) (atomRight ⟨2016,by decide⟩) := by
  have hs : atomSpan ⟨2016,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2016,by decide⟩ = (⟨435822481,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2016,by decide⟩ = (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2016_0_0j0
  · exact n2016_0_0j1
  · exact n2016_0_0j2
  · exact n2016_0_0j3
  · exact n2016_0_0j4
  · exact n2016_0_0j5
  · exact n2016_0_0j6
  · exact n2016_0_0j7
  · exact n2016_0_0j8
  · exact n2016_0_0j9
  · exact n2016_0_0j10
private theorem n2017_0_0j0 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t0
private theorem n2017_0_0j1 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t1
private theorem n2017_0_0j2 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t2
private theorem n2017_0_0j3 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t3
private theorem n2017_0_0j5 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t5
private theorem n2017_0_0j6 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2017_0_0v (fun _ => activeSpan123) n2017_0_0t6
private theorem n2017_0_0j7 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t7
private theorem n2017_0_0j8 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t8
private theorem n2017_0_0j9 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2017_0_0v (by simp) n2017_0_0t9
private theorem n2017_0_0j4 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2017_valid endpointValue2018_valid endpointPass2017_4
private theorem n2017_0_0j10 : SpanFeatureComponent (atomOwner ⟨2017,by decide⟩) 123 (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2017_valid endpointValue2018_valid endpointPass2017_10
theorem atomReplay2017 : Numerics.SpanFeatureBounds (atomOwner ⟨2017,by decide⟩) (atomSpan ⟨2017,by decide⟩) (atomLeft ⟨2017,by decide⟩) (atomRight ⟨2017,by decide⟩) := by
  have hs : atomSpan ⟨2017,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2017,by decide⟩ = (⟨1033072833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2017,by decide⟩ = (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2017_0_0j0
  · exact n2017_0_0j1
  · exact n2017_0_0j2
  · exact n2017_0_0j3
  · exact n2017_0_0j4
  · exact n2017_0_0j5
  · exact n2017_0_0j6
  · exact n2017_0_0j7
  · exact n2017_0_0j8
  · exact n2017_0_0j9
  · exact n2017_0_0j10
private theorem n2018_0_0j0 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t0
private theorem n2018_0_0j1 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t1
private theorem n2018_0_0j2 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t2
private theorem n2018_0_0j3 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t3
private theorem n2018_0_0j5 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t5
private theorem n2018_0_0j6 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2018_0_0v (fun _ => activeSpan123) n2018_0_0t6
private theorem n2018_0_0j7 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t7
private theorem n2018_0_0j8 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t8
private theorem n2018_0_0j9 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2018_0_0v (by simp) n2018_0_0t9
private theorem n2018_0_0j4 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2018_valid endpointValue2019_valid endpointPass2018_4
private theorem n2018_0_0j10 : SpanFeatureComponent (atomOwner ⟨2018,by decide⟩) 123 (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2018_valid endpointValue2019_valid endpointPass2018_10
theorem atomReplay2018 : Numerics.SpanFeatureBounds (atomOwner ⟨2018,by decide⟩) (atomSpan ⟨2018,by decide⟩) (atomLeft ⟨2018,by decide⟩) (atomRight ⟨2018,by decide⟩) := by
  have hs : atomSpan ⟨2018,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2018,by decide⟩ = (⟨3486661921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2018,by decide⟩ = (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2018_0_0j0
  · exact n2018_0_0j1
  · exact n2018_0_0j2
  · exact n2018_0_0j3
  · exact n2018_0_0j4
  · exact n2018_0_0j5
  · exact n2018_0_0j6
  · exact n2018_0_0j7
  · exact n2018_0_0j8
  · exact n2018_0_0j9
  · exact n2018_0_0j10
private theorem n2019_0_0j0 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t0
private theorem n2019_0_0j1 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t1
private theorem n2019_0_0j2 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t2
private theorem n2019_0_0j3 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t3
private theorem n2019_0_0j5 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t5
private theorem n2019_0_0j6 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2019_0_0v (fun _ => activeSpan123) n2019_0_0t6
private theorem n2019_0_0j7 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t7
private theorem n2019_0_0j8 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t8
private theorem n2019_0_0j9 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2019_0_0v (by simp) n2019_0_0t9
private theorem n2019_0_0j4 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2019_valid endpointValue2020_valid endpointPass2019_4
private theorem n2019_0_0j10 : SpanFeatureComponent (atomOwner ⟨2019,by decide⟩) 123 (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) (⟨3941,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2019_valid endpointValue2020_valid endpointPass2019_10
theorem atomReplay2019 : Numerics.SpanFeatureBounds (atomOwner ⟨2019,by decide⟩) (atomSpan ⟨2019,by decide⟩) (atomLeft ⟨2019,by decide⟩) (atomRight ⟨2019,by decide⟩) := by
  have hs : atomSpan ⟨2019,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2019,by decide⟩ = (⟨27893625409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2019,by decide⟩ = (⟨3941,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2019_0_0j0
  · exact n2019_0_0j1
  · exact n2019_0_0j2
  · exact n2019_0_0j3
  · exact n2019_0_0j4
  · exact n2019_0_0j5
  · exact n2019_0_0j6
  · exact n2019_0_0j7
  · exact n2019_0_0j8
  · exact n2019_0_0j9
  · exact n2019_0_0j10
private theorem n2020_0_0j0 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t0
private theorem n2020_0_0j1 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t1
private theorem n2020_0_0j2 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t2
private theorem n2020_0_0j3 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t3
private theorem n2020_0_0j5 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t5
private theorem n2020_0_0j6 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2020_0_0v (fun _ => activeSpan123) n2020_0_0t6
private theorem n2020_0_0j7 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t7
private theorem n2020_0_0j8 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t8
private theorem n2020_0_0j9 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2020_0_0v (by simp) n2020_0_0t9
private theorem n2020_0_0j4 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2020_valid endpointValue2021_valid endpointPass2020_4
private theorem n2020_0_0j10 : SpanFeatureComponent (atomOwner ⟨2020,by decide⟩) 123 (⟨3941,6400,by decide,by decide⟩ : ℚ) (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2020_valid endpointValue2021_valid endpointPass2020_10
theorem atomReplay2020 : Numerics.SpanFeatureBounds (atomOwner ⟨2020,by decide⟩) (atomSpan ⟨2020,by decide⟩) (atomLeft ⟨2020,by decide⟩) (atomRight ⟨2020,by decide⟩) := by
  have hs : atomSpan ⟨2020,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2020,by decide⟩ = (⟨3941,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2020,by decide⟩ = (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2020_0_0j0
  · exact n2020_0_0j1
  · exact n2020_0_0j2
  · exact n2020_0_0j3
  · exact n2020_0_0j4
  · exact n2020_0_0j5
  · exact n2020_0_0j6
  · exact n2020_0_0j7
  · exact n2020_0_0j8
  · exact n2020_0_0j9
  · exact n2020_0_0j10
private theorem n2021_0_0j0 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t0
private theorem n2021_0_0j1 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t1
private theorem n2021_0_0j2 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t2
private theorem n2021_0_0j3 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t3
private theorem n2021_0_0j5 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t5
private theorem n2021_0_0j6 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2021_0_0v (fun _ => activeSpan123) n2021_0_0t6
private theorem n2021_0_0j7 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t7
private theorem n2021_0_0j8 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t8
private theorem n2021_0_0j9 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2021_0_0v (by simp) n2021_0_0t9
private theorem n2021_0_0j4 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2021_valid endpointValue2022_valid endpointPass2021_4
private theorem n2021_0_0j10 : SpanFeatureComponent (atomOwner ⟨2021,by decide⟩) 123 (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2021_valid endpointValue2022_valid endpointPass2021_10
theorem atomReplay2021 : Numerics.SpanFeatureBounds (atomOwner ⟨2021,by decide⟩) (atomSpan ⟨2021,by decide⟩) (atomLeft ⟨2021,by decide⟩) (atomRight ⟨2021,by decide⟩) := by
  have hs : atomSpan ⟨2021,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2021,by decide⟩ = (⟨27894288959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2021,by decide⟩ = (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2021_0_0j0
  · exact n2021_0_0j1
  · exact n2021_0_0j2
  · exact n2021_0_0j3
  · exact n2021_0_0j4
  · exact n2021_0_0j5
  · exact n2021_0_0j6
  · exact n2021_0_0j7
  · exact n2021_0_0j8
  · exact n2021_0_0j9
  · exact n2021_0_0j10
private theorem n2022_0_0j0 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t0
private theorem n2022_0_0j1 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t1
private theorem n2022_0_0j2 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t2
private theorem n2022_0_0j3 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t3
private theorem n2022_0_0j5 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t5
private theorem n2022_0_0j6 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2022_0_0v (fun _ => activeSpan123) n2022_0_0t6
private theorem n2022_0_0j7 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t7
private theorem n2022_0_0j8 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t8
private theorem n2022_0_0j9 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2022_0_0v (by simp) n2022_0_0t9
private theorem n2022_0_0j4 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2022_valid endpointValue2023_valid endpointPass2022_4
private theorem n2022_0_0j10 : SpanFeatureComponent (atomOwner ⟨2022,by decide⟩) 123 (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2022_valid endpointValue2023_valid endpointPass2022_10
theorem atomReplay2022 : Numerics.SpanFeatureBounds (atomOwner ⟨2022,by decide⟩) (atomSpan ⟨2022,by decide⟩) (atomLeft ⟨2022,by decide⟩) (atomRight ⟨2022,by decide⟩) := by
  have hs : atomSpan ⟨2022,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2022,by decide⟩ = (⟨3486827807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2022,by decide⟩ = (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2022_0_0j0
  · exact n2022_0_0j1
  · exact n2022_0_0j2
  · exact n2022_0_0j3
  · exact n2022_0_0j4
  · exact n2022_0_0j5
  · exact n2022_0_0j6
  · exact n2022_0_0j7
  · exact n2022_0_0j8
  · exact n2022_0_0j9
  · exact n2022_0_0j10
private theorem n2023_0_0j0 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t0
private theorem n2023_0_0j1 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t1
private theorem n2023_0_0j2 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t2
private theorem n2023_0_0j3 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t3
private theorem n2023_0_0j5 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t5
private theorem n2023_0_0j6 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2023_0_0v (fun _ => activeSpan123) n2023_0_0t6
private theorem n2023_0_0j7 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t7
private theorem n2023_0_0j8 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t8
private theorem n2023_0_0j9 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2023_0_0v (by simp) n2023_0_0t9
private theorem n2023_0_0j4 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2023_valid endpointValue2024_valid endpointPass2023_4
private theorem n2023_0_0j10 : SpanFeatureComponent (atomOwner ⟨2023,by decide⟩) 123 (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) (⟨435863951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2023_valid endpointValue2024_valid endpointPass2023_10
theorem atomReplay2023 : Numerics.SpanFeatureBounds (atomOwner ⟨2023,by decide⟩) (atomSpan ⟨2023,by decide⟩) (atomLeft ⟨2023,by decide⟩) (atomRight ⟨2023,by decide⟩) := by
  have hs : atomSpan ⟨2023,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2023,by decide⟩ = (⟨1033146559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2023,by decide⟩ = (⟨435863951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2023_0_0j0
  · exact n2023_0_0j1
  · exact n2023_0_0j2
  · exact n2023_0_0j3
  · exact n2023_0_0j4
  · exact n2023_0_0j5
  · exact n2023_0_0j6
  · exact n2023_0_0j7
  · exact n2023_0_0j8
  · exact n2023_0_0j9
  · exact n2023_0_0j10
private theorem n2024_0_0j0 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t0
private theorem n2024_0_0j1 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t1
private theorem n2024_0_0j2 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t2
private theorem n2024_0_0j3 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t3
private theorem n2024_0_0j5 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t5
private theorem n2024_0_0j6 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2024_0_0v (fun _ => activeSpan123) n2024_0_0t6
private theorem n2024_0_0j7 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t7
private theorem n2024_0_0j8 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t8
private theorem n2024_0_0j9 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2024_0_0v (by simp) n2024_0_0t9
private theorem n2024_0_0j4 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2024_valid endpointValue2025_valid endpointPass2024_4
private theorem n2024_0_0j10 : SpanFeatureComponent (atomOwner ⟨2024,by decide⟩) 123 (⟨435863951,707788800,by decide,by decide⟩ : ℚ) (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2024_valid endpointValue2025_valid endpointPass2024_10
theorem atomReplay2024 : Numerics.SpanFeatureBounds (atomOwner ⟨2024,by decide⟩) (atomSpan ⟨2024,by decide⟩) (atomLeft ⟨2024,by decide⟩) (atomRight ⟨2024,by decide⟩) := by
  have hs : atomSpan ⟨2024,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2024,by decide⟩ = (⟨435863951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2024,by decide⟩ = (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2024_0_0j0
  · exact n2024_0_0j1
  · exact n2024_0_0j2
  · exact n2024_0_0j3
  · exact n2024_0_0j4
  · exact n2024_0_0j5
  · exact n2024_0_0j6
  · exact n2024_0_0j7
  · exact n2024_0_0j8
  · exact n2024_0_0j9
  · exact n2024_0_0j10
private theorem n2025_0_0j0 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t0
private theorem n2025_0_0j1 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t1
private theorem n2025_0_0j2 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t2
private theorem n2025_0_0j3 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t3
private theorem n2025_0_0j5 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t5
private theorem n2025_0_0j6 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2025_0_0v (fun _ => activeSpan123) n2025_0_0t6
private theorem n2025_0_0j7 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t7
private theorem n2025_0_0j8 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t8
private theorem n2025_0_0j9 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2025_0_0v (by simp) n2025_0_0t9
private theorem n2025_0_0j4 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2025_valid endpointValue2026_valid endpointPass2025_4
private theorem n2025_0_0j10 : SpanFeatureComponent (atomOwner ⟨2025,by decide⟩) 123 (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) (⟨129147999,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2025_valid endpointValue2026_valid endpointPass2025_10
theorem atomReplay2025 : Numerics.SpanFeatureBounds (atomOwner ⟨2025,by decide⟩) (atomSpan ⟨2025,by decide⟩) (atomLeft ⟨2025,by decide⟩) (atomRight ⟨2025,by decide⟩) := by
  have hs : atomSpan ⟨2025,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2025,by decide⟩ = (⟨27895629763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2025,by decide⟩ = (⟨129147999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2025_0_0j0
  · exact n2025_0_0j1
  · exact n2025_0_0j2
  · exact n2025_0_0j3
  · exact n2025_0_0j4
  · exact n2025_0_0j5
  · exact n2025_0_0j6
  · exact n2025_0_0j7
  · exact n2025_0_0j8
  · exact n2025_0_0j9
  · exact n2025_0_0j10
private theorem n2026_0_0j0 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t0
private theorem n2026_0_0j1 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t1
private theorem n2026_0_0j2 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t2
private theorem n2026_0_0j3 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t3
private theorem n2026_0_0j5 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t5
private theorem n2026_0_0j6 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2026_0_0v (fun _ => activeSpan123) n2026_0_0t6
private theorem n2026_0_0j7 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t7
private theorem n2026_0_0j8 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t8
private theorem n2026_0_0j9 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2026_0_0v (by simp) n2026_0_0t9
private theorem n2026_0_0j4 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2026_valid endpointValue2027_valid endpointPass2026_4
private theorem n2026_0_0j10 : SpanFeatureComponent (atomOwner ⟨2026,by decide⟩) 123 (⟨129147999,209715200,by decide,by decide⟩ : ℚ) (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2026_valid endpointValue2027_valid endpointPass2026_10
theorem atomReplay2026 : Numerics.SpanFeatureBounds (atomOwner ⟨2026,by decide⟩) (atomSpan ⟨2026,by decide⟩) (atomLeft ⟨2026,by decide⟩) (atomRight ⟨2026,by decide⟩) := by
  have hs : atomSpan ⟨2026,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2026,by decide⟩ = (⟨129147999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2026,by decide⟩ = (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2026_0_0j0
  · exact n2026_0_0j1
  · exact n2026_0_0j2
  · exact n2026_0_0j3
  · exact n2026_0_0j4
  · exact n2026_0_0j5
  · exact n2026_0_0j6
  · exact n2026_0_0j7
  · exact n2026_0_0j8
  · exact n2026_0_0j9
  · exact n2026_0_0j10
private theorem n2027_0_0j0 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t0
private theorem n2027_0_0j1 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t1
private theorem n2027_0_0j2 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t2
private theorem n2027_0_0j3 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t3
private theorem n2027_0_0j5 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t5
private theorem n2027_0_0j6 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2027_0_0v (fun _ => activeSpan123) n2027_0_0t6
private theorem n2027_0_0j7 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t7
private theorem n2027_0_0j8 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t8
private theorem n2027_0_0j9 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2027_0_0v (by simp) n2027_0_0t9
private theorem n2027_0_0j4 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2027_valid endpointValue2028_valid endpointPass2027_4
private theorem n2027_0_0j10 : SpanFeatureComponent (atomOwner ⟨2027,by decide⟩) 123 (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) (⟨54485639,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2027_valid endpointValue2028_valid endpointPass2027_10
theorem atomReplay2027 : Numerics.SpanFeatureBounds (atomOwner ⟨2027,by decide⟩) (atomSpan ⟨2027,by decide⟩) (atomLeft ⟨2027,by decide⟩) (atomRight ⟨2027,by decide⟩) := by
  have hs : atomSpan ⟨2027,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2027,by decide⟩ = (⟨27896306921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2027,by decide⟩ = (⟨54485639,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2027_0_0j0
  · exact n2027_0_0j1
  · exact n2027_0_0j2
  · exact n2027_0_0j3
  · exact n2027_0_0j4
  · exact n2027_0_0j5
  · exact n2027_0_0j6
  · exact n2027_0_0j7
  · exact n2027_0_0j8
  · exact n2027_0_0j9
  · exact n2027_0_0j10
private theorem n2028_0_0j0 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t0
private theorem n2028_0_0j1 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t1
private theorem n2028_0_0j2 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t2
private theorem n2028_0_0j3 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t3
private theorem n2028_0_0j5 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t5
private theorem n2028_0_0j6 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2028_0_0v (fun _ => activeSpan123) n2028_0_0t6
private theorem n2028_0_0j7 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t7
private theorem n2028_0_0j8 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t8
private theorem n2028_0_0j9 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2028_0_0v (by simp) n2028_0_0t9
private theorem n2028_0_0j4 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2028_valid endpointValue2029_valid endpointPass2028_4
private theorem n2028_0_0j10 : SpanFeatureComponent (atomOwner ⟨2028,by decide⟩) 123 (⟨54485639,88473600,by decide,by decide⟩ : ℚ) (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2028_valid endpointValue2029_valid endpointPass2028_10
theorem atomReplay2028 : Numerics.SpanFeatureBounds (atomOwner ⟨2028,by decide⟩) (atomSpan ⟨2028,by decide⟩) (atomLeft ⟨2028,by decide⟩) (atomRight ⟨2028,by decide⟩) := by
  have hs : atomSpan ⟨2028,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2028,by decide⟩ = (⟨54485639,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2028,by decide⟩ = (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2028_0_0j0
  · exact n2028_0_0j1
  · exact n2028_0_0j2
  · exact n2028_0_0j3
  · exact n2028_0_0j4
  · exact n2028_0_0j5
  · exact n2028_0_0j6
  · exact n2028_0_0j7
  · exact n2028_0_0j8
  · exact n2028_0_0j9
  · exact n2028_0_0j10
private theorem n2029_0_0j0 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t0
private theorem n2029_0_0j1 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t1
private theorem n2029_0_0j2 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t2
private theorem n2029_0_0j3 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t3
private theorem n2029_0_0j5 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t5
private theorem n2029_0_0j6 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2029_0_0v (fun _ => activeSpan123) n2029_0_0t6
private theorem n2029_0_0j7 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t7
private theorem n2029_0_0j8 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t8
private theorem n2029_0_0j9 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2029_0_0v (by simp) n2029_0_0t9
private theorem n2029_0_0j4 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2029_valid endpointValue2030_valid endpointPass2029_4
private theorem n2029_0_0j10 : SpanFeatureComponent (atomOwner ⟨2029,by decide⟩) 123 (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2029_valid endpointValue2030_valid endpointPass2029_10
theorem atomReplay2029 : Numerics.SpanFeatureBounds (atomOwner ⟨2029,by decide⟩) (atomSpan ⟨2029,by decide⟩) (atomLeft ⟨2029,by decide⟩) (atomRight ⟨2029,by decide⟩) := by
  have hs : atomSpan ⟨2029,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2029,by decide⟩ = (⟨1033221797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2029,by decide⟩ = (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2029_0_0j0
  · exact n2029_0_0j1
  · exact n2029_0_0j2
  · exact n2029_0_0j3
  · exact n2029_0_0j4
  · exact n2029_0_0j5
  · exact n2029_0_0j6
  · exact n2029_0_0j7
  · exact n2029_0_0j8
  · exact n2029_0_0j9
  · exact n2029_0_0j10
private theorem n2030_0_0j0 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t0
private theorem n2030_0_0j1 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t1
private theorem n2030_0_0j2 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t2
private theorem n2030_0_0j3 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t3
private theorem n2030_0_0j5 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t5
private theorem n2030_0_0j6 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2030_0_0v (fun _ => activeSpan123) n2030_0_0t6
private theorem n2030_0_0j7 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t7
private theorem n2030_0_0j8 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t8
private theorem n2030_0_0j9 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2030_0_0v (by simp) n2030_0_0t9
private theorem n2030_0_0j4 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2030_valid endpointValue2031_valid endpointPass2030_4
private theorem n2030_0_0j10 : SpanFeatureComponent (atomOwner ⟨2030,by decide⟩) 123 (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2030_valid endpointValue2031_valid endpointPass2030_10
theorem atomReplay2030 : Numerics.SpanFeatureBounds (atomOwner ⟨2030,by decide⟩) (atomSpan ⟨2030,by decide⟩) (atomLeft ⟨2030,by decide⟩) (atomRight ⟨2030,by decide⟩) := by
  have hs : atomSpan ⟨2030,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2030,by decide⟩ = (⟨3487166371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2030,by decide⟩ = (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2030_0_0j0
  · exact n2030_0_0j1
  · exact n2030_0_0j2
  · exact n2030_0_0j3
  · exact n2030_0_0j4
  · exact n2030_0_0j5
  · exact n2030_0_0j6
  · exact n2030_0_0j7
  · exact n2030_0_0j8
  · exact n2030_0_0j9
  · exact n2030_0_0j10
private theorem n2031_0_0j0 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t0
private theorem n2031_0_0j1 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t1
private theorem n2031_0_0j2 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t2
private theorem n2031_0_0j3 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t3
private theorem n2031_0_0j5 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t5
private theorem n2031_0_0j6 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2031_0_0v (fun _ => activeSpan123) n2031_0_0t6
private theorem n2031_0_0j7 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t7
private theorem n2031_0_0j8 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t8
private theorem n2031_0_0j9 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2031_0_0v (by simp) n2031_0_0t9
private theorem n2031_0_0j4 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2031_valid endpointValue2032_valid endpointPass2031_4
private theorem n2031_0_0j10 : SpanFeatureComponent (atomOwner ⟨2031,by decide⟩) 123 (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) (⟨16144687,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2031_valid endpointValue2032_valid endpointPass2031_10
theorem atomReplay2031 : Numerics.SpanFeatureBounds (atomOwner ⟨2031,by decide⟩) (atomSpan ⟨2031,by decide⟩) (atomLeft ⟨2031,by decide⟩) (atomRight ⟨2031,by decide⟩) := by
  have hs : atomSpan ⟨2031,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2031,by decide⟩ = (⟨27897674509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2031,by decide⟩ = (⟨16144687,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2031_0_0j0
  · exact n2031_0_0j1
  · exact n2031_0_0j2
  · exact n2031_0_0j3
  · exact n2031_0_0j4
  · exact n2031_0_0j5
  · exact n2031_0_0j6
  · exact n2031_0_0j7
  · exact n2031_0_0j8
  · exact n2031_0_0j9
  · exact n2031_0_0j10
private theorem n2032_0_0j0 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t0
private theorem n2032_0_0j1 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t1
private theorem n2032_0_0j2 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t2
private theorem n2032_0_0j3 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t3
private theorem n2032_0_0j5 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t5
private theorem n2032_0_0j6 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2032_0_0v (fun _ => activeSpan123) n2032_0_0t6
private theorem n2032_0_0j7 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t7
private theorem n2032_0_0j8 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t8
private theorem n2032_0_0j9 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2032_0_0v (by simp) n2032_0_0t9
private theorem n2032_0_0j4 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2032_valid endpointValue2033_valid endpointPass2032_4
private theorem n2032_0_0j10 : SpanFeatureComponent (atomOwner ⟨2032,by decide⟩) 123 (⟨16144687,26214400,by decide,by decide⟩ : ℚ) (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2032_valid endpointValue2033_valid endpointPass2032_10
theorem atomReplay2032 : Numerics.SpanFeatureBounds (atomOwner ⟨2032,by decide⟩) (atomSpan ⟨2032,by decide⟩) (atomLeft ⟨2032,by decide⟩) (atomRight ⟨2032,by decide⟩) := by
  have hs : atomSpan ⟨2032,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2032,by decide⟩ = (⟨16144687,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2032,by decide⟩ = (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2032_0_0j0
  · exact n2032_0_0j1
  · exact n2032_0_0j2
  · exact n2032_0_0j3
  · exact n2032_0_0j4
  · exact n2032_0_0j5
  · exact n2032_0_0j6
  · exact n2032_0_0j7
  · exact n2032_0_0j8
  · exact n2032_0_0j9
  · exact n2032_0_0j10
private theorem n2033_0_0j0 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t0
private theorem n2033_0_0j1 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t1
private theorem n2033_0_0j2 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t2
private theorem n2033_0_0j3 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t3
private theorem n2033_0_0j5 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t5
private theorem n2033_0_0j6 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2033_0_0v (fun _ => activeSpan123) n2033_0_0t6
private theorem n2033_0_0j7 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t7
private theorem n2033_0_0j8 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t8
private theorem n2033_0_0j9 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2033_0_0v (by simp) n2033_0_0t9
private theorem n2033_0_0j4 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2033_valid endpointValue2034_valid endpointPass2033_4
private theorem n2033_0_0j10 : SpanFeatureComponent (atomOwner ⟨2033,by decide⟩) 123 (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2033_valid endpointValue2034_valid endpointPass2033_10
theorem atomReplay2033 : Numerics.SpanFeatureBounds (atomOwner ⟨2033,by decide⟩) (atomSpan ⟨2033,by decide⟩) (atomLeft ⟨2033,by decide⟩) (atomRight ⟨2033,by decide⟩) := by
  have hs : atomSpan ⟨2033,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2033,by decide⟩ = (⟨27898364843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2033,by decide⟩ = (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2033_0_0j0
  · exact n2033_0_0j1
  · exact n2033_0_0j2
  · exact n2033_0_0j3
  · exact n2033_0_0j4
  · exact n2033_0_0j5
  · exact n2033_0_0j6
  · exact n2033_0_0j7
  · exact n2033_0_0j8
  · exact n2033_0_0j9
  · exact n2033_0_0j10
private theorem n2034_0_0j0 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t0
private theorem n2034_0_0j1 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t1
private theorem n2034_0_0j2 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t2
private theorem n2034_0_0j3 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t3
private theorem n2034_0_0j5 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t5
private theorem n2034_0_0j6 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2034_0_0v (fun _ => activeSpan123) n2034_0_0t6
private theorem n2034_0_0j7 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t7
private theorem n2034_0_0j8 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t8
private theorem n2034_0_0j9 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2034_0_0v (by simp) n2034_0_0t9
private theorem n2034_0_0j4 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2034_valid endpointValue2035_valid endpointPass2034_4
private theorem n2034_0_0j10 : SpanFeatureComponent (atomOwner ⟨2034,by decide⟩) 123 (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2034_valid endpointValue2035_valid endpointPass2034_10
theorem atomReplay2034 : Numerics.SpanFeatureBounds (atomOwner ⟨2034,by decide⟩) (atomSpan ⟨2034,by decide⟩) (atomLeft ⟨2034,by decide⟩) (atomRight ⟨2034,by decide⟩) := by
  have hs : atomSpan ⟨2034,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2034,by decide⟩ = (⟨3487338953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2034,by decide⟩ = (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2034_0_0j0
  · exact n2034_0_0j1
  · exact n2034_0_0j2
  · exact n2034_0_0j3
  · exact n2034_0_0j4
  · exact n2034_0_0j5
  · exact n2034_0_0j6
  · exact n2034_0_0j7
  · exact n2034_0_0j8
  · exact n2034_0_0j9
  · exact n2034_0_0j10
private theorem n2035_0_0j0 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t0
private theorem n2035_0_0j1 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t1
private theorem n2035_0_0j2 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t2
private theorem n2035_0_0j3 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t3
private theorem n2035_0_0j5 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t5
private theorem n2035_0_0j6 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2035_0_0v (fun _ => activeSpan123) n2035_0_0t6
private theorem n2035_0_0j7 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t7
private theorem n2035_0_0j8 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t8
private theorem n2035_0_0j9 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2035_0_0v (by simp) n2035_0_0t9
private theorem n2035_0_0j4 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2035_valid endpointValue2036_valid endpointPass2035_4
private theorem n2035_0_0j10 : SpanFeatureComponent (atomOwner ⟨2035,by decide⟩) 123 (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) (⟨6811379,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2035_valid endpointValue2036_valid endpointPass2035_10
theorem atomReplay2035 : Numerics.SpanFeatureBounds (atomOwner ⟨2035,by decide⟩) (atomSpan ⟨2035,by decide⟩) (atomLeft ⟨2035,by decide⟩) (atomRight ⟨2035,by decide⟩) := by
  have hs : atomSpan ⟨2035,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2035,by decide⟩ = (⟨1033298499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2035,by decide⟩ = (⟨6811379,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2035_0_0j0
  · exact n2035_0_0j1
  · exact n2035_0_0j2
  · exact n2035_0_0j3
  · exact n2035_0_0j4
  · exact n2035_0_0j5
  · exact n2035_0_0j6
  · exact n2035_0_0j7
  · exact n2035_0_0j8
  · exact n2035_0_0j9
  · exact n2035_0_0j10
private theorem n2036_0_0j0 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t0
private theorem n2036_0_0j1 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t1
private theorem n2036_0_0j2 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t2
private theorem n2036_0_0j3 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t3
private theorem n2036_0_0j5 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t5
private theorem n2036_0_0j6 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2036_0_0v (fun _ => activeSpan123) n2036_0_0t6
private theorem n2036_0_0j7 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t7
private theorem n2036_0_0j8 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t8
private theorem n2036_0_0j9 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2036_0_0v (by simp) n2036_0_0t9
private theorem n2036_0_0j4 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2036_valid endpointValue2037_valid endpointPass2036_4
private theorem n2036_0_0j10 : SpanFeatureComponent (atomOwner ⟨2036,by decide⟩) 123 (⟨6811379,11059200,by decide,by decide⟩ : ℚ) (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2036_valid endpointValue2037_valid endpointPass2036_10
theorem atomReplay2036 : Numerics.SpanFeatureBounds (atomOwner ⟨2036,by decide⟩) (atomSpan ⟨2036,by decide⟩) (atomLeft ⟨2036,by decide⟩) (atomRight ⟨2036,by decide⟩) := by
  have hs : atomSpan ⟨2036,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2036,by decide⟩ = (⟨6811379,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2036,by decide⟩ = (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2036_0_0j0
  · exact n2036_0_0j1
  · exact n2036_0_0j2
  · exact n2036_0_0j3
  · exact n2036_0_0j4
  · exact n2036_0_0j5
  · exact n2036_0_0j6
  · exact n2036_0_0j7
  · exact n2036_0_0j8
  · exact n2036_0_0j9
  · exact n2036_0_0j10
private theorem n2037_0_0j0 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t0
private theorem n2037_0_0j1 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t1
private theorem n2037_0_0j2 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t2
private theorem n2037_0_0j3 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t3
private theorem n2037_0_0j5 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t5
private theorem n2037_0_0j6 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2037_0_0v (fun _ => activeSpan123) n2037_0_0t6
private theorem n2037_0_0j7 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t7
private theorem n2037_0_0j8 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t8
private theorem n2037_0_0j9 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2037_0_0v (by simp) n2037_0_0t9
private theorem n2037_0_0j4 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2037_valid endpointValue2038_valid endpointPass2037_4
private theorem n2037_0_0j10 : SpanFeatureComponent (atomOwner ⟨2037,by decide⟩) 123 (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) (⟨129167173,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2037_valid endpointValue2038_valid endpointPass2037_10
theorem atomReplay2037 : Numerics.SpanFeatureBounds (atomOwner ⟨2037,by decide⟩) (atomSpan ⟨2037,by decide⟩) (atomLeft ⟨2037,by decide⟩) (atomRight ⟨2037,by decide⟩) := by
  have hs : atomSpan ⟨2037,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2037,by decide⟩ = (⟨27899758351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2037,by decide⟩ = (⟨129167173,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2037_0_0j0
  · exact n2037_0_0j1
  · exact n2037_0_0j2
  · exact n2037_0_0j3
  · exact n2037_0_0j4
  · exact n2037_0_0j5
  · exact n2037_0_0j6
  · exact n2037_0_0j7
  · exact n2037_0_0j8
  · exact n2037_0_0j9
  · exact n2037_0_0j10
private theorem n2038_0_0j0 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t0
private theorem n2038_0_0j1 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t1
private theorem n2038_0_0j2 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t2
private theorem n2038_0_0j3 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t3
private theorem n2038_0_0j5 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t5
private theorem n2038_0_0j6 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2038_0_0v (fun _ => activeSpan123) n2038_0_0t6
private theorem n2038_0_0j7 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t7
private theorem n2038_0_0j8 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t8
private theorem n2038_0_0j9 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2038_0_0v (by simp) n2038_0_0t9
private theorem n2038_0_0j4 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2038_valid endpointValue2039_valid endpointPass2038_4
private theorem n2038_0_0j10 : SpanFeatureComponent (atomOwner ⟨2038,by decide⟩) 123 (⟨129167173,209715200,by decide,by decide⟩ : ℚ) (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2038_valid endpointValue2039_valid endpointPass2038_10
theorem atomReplay2038 : Numerics.SpanFeatureBounds (atomOwner ⟨2038,by decide⟩) (atomSpan ⟨2038,by decide⟩) (atomLeft ⟨2038,by decide⟩) (atomRight ⟨2038,by decide⟩) := by
  have hs : atomSpan ⟨2038,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2038,by decide⟩ = (⟨129167173,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2038,by decide⟩ = (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2038_0_0j0
  · exact n2038_0_0j1
  · exact n2038_0_0j2
  · exact n2038_0_0j3
  · exact n2038_0_0j4
  · exact n2038_0_0j5
  · exact n2038_0_0j6
  · exact n2038_0_0j7
  · exact n2038_0_0j8
  · exact n2038_0_0j9
  · exact n2038_0_0j10
private theorem n2039_0_0j0 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t0
private theorem n2039_0_0j1 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t1
private theorem n2039_0_0j2 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t2
private theorem n2039_0_0j3 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t3
private theorem n2039_0_0j5 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t5
private theorem n2039_0_0j6 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2039_0_0v (fun _ => activeSpan123) n2039_0_0t6
private theorem n2039_0_0j7 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t7
private theorem n2039_0_0j8 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t8
private theorem n2039_0_0j9 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2039_0_0v (by simp) n2039_0_0t9
private theorem n2039_0_0j4 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2039_valid endpointValue2040_valid endpointPass2039_4
private theorem n2039_0_0j10 : SpanFeatureComponent (atomOwner ⟨2039,by decide⟩) 123 (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) (⟨435950227,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2039_valid endpointValue2040_valid endpointPass2039_10
theorem atomReplay2039 : Numerics.SpanFeatureBounds (atomOwner ⟨2039,by decide⟩) (atomSpan ⟨2039,by decide⟩) (atomLeft ⟨2039,by decide⟩) (atomRight ⟨2039,by decide⟩) := by
  have hs : atomSpan ⟨2039,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2039,by decide⟩ = (⟨27900461429,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2039,by decide⟩ = (⟨435950227,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2039_0_0j0
  · exact n2039_0_0j1
  · exact n2039_0_0j2
  · exact n2039_0_0j3
  · exact n2039_0_0j4
  · exact n2039_0_0j5
  · exact n2039_0_0j6
  · exact n2039_0_0j7
  · exact n2039_0_0j8
  · exact n2039_0_0j9
  · exact n2039_0_0j10
private theorem n2040_0_0j0 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t0
private theorem n2040_0_0j1 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t1
private theorem n2040_0_0j2 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t2
private theorem n2040_0_0j3 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t3
private theorem n2040_0_0j5 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t5
private theorem n2040_0_0j6 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2040_0_0v (fun _ => activeSpan123) n2040_0_0t6
private theorem n2040_0_0j7 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t7
private theorem n2040_0_0j8 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t8
private theorem n2040_0_0j9 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2040_0_0v (by simp) n2040_0_0t9
private theorem n2040_0_0j4 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2040_valid endpointValue2041_valid endpointPass2040_4
private theorem n2040_0_0j10 : SpanFeatureComponent (atomOwner ⟨2040,by decide⟩) 123 (⟨435950227,707788800,by decide,by decide⟩ : ℚ) (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2040_valid endpointValue2041_valid endpointPass2040_10
theorem atomReplay2040 : Numerics.SpanFeatureBounds (atomOwner ⟨2040,by decide⟩) (atomSpan ⟨2040,by decide⟩) (atomLeft ⟨2040,by decide⟩) (atomRight ⟨2040,by decide⟩) := by
  have hs : atomSpan ⟨2040,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2040,by decide⟩ = (⟨435950227,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2040,by decide⟩ = (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2040_0_0j0
  · exact n2040_0_0j1
  · exact n2040_0_0j2
  · exact n2040_0_0j3
  · exact n2040_0_0j4
  · exact n2040_0_0j5
  · exact n2040_0_0j6
  · exact n2040_0_0j7
  · exact n2040_0_0j8
  · exact n2040_0_0j9
  · exact n2040_0_0j10
private theorem n2041_0_0j0 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t0
private theorem n2041_0_0j1 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t1
private theorem n2041_0_0j2 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t2
private theorem n2041_0_0j3 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t3
private theorem n2041_0_0j5 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t5
private theorem n2041_0_0j6 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2041_0_0v (fun _ => activeSpan123) n2041_0_0t6
private theorem n2041_0_0j7 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t7
private theorem n2041_0_0j8 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t8
private theorem n2041_0_0j9 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2041_0_0v (by simp) n2041_0_0t9
private theorem n2041_0_0j4 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2041_valid endpointValue2042_valid endpointPass2041_4
private theorem n2041_0_0j10 : SpanFeatureComponent (atomOwner ⟨2041,by decide⟩) 123 (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2041_valid endpointValue2042_valid endpointPass2041_10
theorem atomReplay2041 : Numerics.SpanFeatureBounds (atomOwner ⟨2041,by decide⟩) (atomSpan ⟨2041,by decide⟩) (atomLeft ⟨2041,by decide⟩) (atomRight ⟨2041,by decide⟩) := by
  have hs : atomSpan ⟨2041,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2041,by decide⟩ = (⟨1033376617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2041,by decide⟩ = (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2041_0_0j0
  · exact n2041_0_0j1
  · exact n2041_0_0j2
  · exact n2041_0_0j3
  · exact n2041_0_0j4
  · exact n2041_0_0j5
  · exact n2041_0_0j6
  · exact n2041_0_0j7
  · exact n2041_0_0j8
  · exact n2041_0_0j9
  · exact n2041_0_0j10
private theorem n2042_0_0j0 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t0
private theorem n2042_0_0j1 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t1
private theorem n2042_0_0j2 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t2
private theorem n2042_0_0j3 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t3
private theorem n2042_0_0j5 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t5
private theorem n2042_0_0j6 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2042_0_0v (fun _ => activeSpan123) n2042_0_0t6
private theorem n2042_0_0j7 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t7
private theorem n2042_0_0j8 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t8
private theorem n2042_0_0j9 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2042_0_0v (by simp) n2042_0_0t9
private theorem n2042_0_0j4 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2042_valid endpointValue2043_valid endpointPass2042_4
private theorem n2042_0_0j10 : SpanFeatureComponent (atomOwner ⟨2042,by decide⟩) 123 (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2042_valid endpointValue2043_valid endpointPass2042_10
theorem atomReplay2042 : Numerics.SpanFeatureBounds (atomOwner ⟨2042,by decide⟩) (atomSpan ⟨2042,by decide⟩) (atomLeft ⟨2042,by decide⟩) (atomRight ⟨2042,by decide⟩) := by
  have hs : atomSpan ⟨2042,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2042,by decide⟩ = (⟨3487690477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2042,by decide⟩ = (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2042_0_0j0
  · exact n2042_0_0j1
  · exact n2042_0_0j2
  · exact n2042_0_0j3
  · exact n2042_0_0j4
  · exact n2042_0_0j5
  · exact n2042_0_0j6
  · exact n2042_0_0j7
  · exact n2042_0_0j8
  · exact n2042_0_0j9
  · exact n2042_0_0j10
private theorem n2043_0_0j0 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t0
private theorem n2043_0_0j1 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t1
private theorem n2043_0_0j2 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t2
private theorem n2043_0_0j3 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t3
private theorem n2043_0_0j5 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t5
private theorem n2043_0_0j6 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2043_0_0v (fun _ => activeSpan123) n2043_0_0t6
private theorem n2043_0_0j7 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t7
private theorem n2043_0_0j8 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t8
private theorem n2043_0_0j9 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2043_0_0v (by simp) n2043_0_0t9
private theorem n2043_0_0j4 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2043_valid endpointValue2044_valid endpointPass2043_4
private theorem n2043_0_0j10 : SpanFeatureComponent (atomOwner ⟨2043,by decide⟩) 123 (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) (⟨2018391,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2043_valid endpointValue2044_valid endpointPass2043_10
theorem atomReplay2043 : Numerics.SpanFeatureBounds (atomOwner ⟨2043,by decide⟩) (atomSpan ⟨2043,by decide⟩) (atomLeft ⟨2043,by decide⟩) (atomRight ⟨2043,by decide⟩) := by
  have hs : atomSpan ⟨2043,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2043,by decide⟩ = (⟨27901879993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2043,by decide⟩ = (⟨2018391,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2043_0_0j0
  · exact n2043_0_0j1
  · exact n2043_0_0j2
  · exact n2043_0_0j3
  · exact n2043_0_0j4
  · exact n2043_0_0j5
  · exact n2043_0_0j6
  · exact n2043_0_0j7
  · exact n2043_0_0j8
  · exact n2043_0_0j9
  · exact n2043_0_0j10
private theorem n2044_0_0j0 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t0
private theorem n2044_0_0j1 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t1
private theorem n2044_0_0j2 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t2
private theorem n2044_0_0j3 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t3
private theorem n2044_0_0j5 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t5
private theorem n2044_0_0j6 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2044_0_0v (fun _ => activeSpan123) n2044_0_0t6
private theorem n2044_0_0j7 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t7
private theorem n2044_0_0j8 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t8
private theorem n2044_0_0j9 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2044_0_0v (by simp) n2044_0_0t9
private theorem n2044_0_0j4 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2044_valid endpointValue2045_valid endpointPass2044_4
private theorem n2044_0_0j10 : SpanFeatureComponent (atomOwner ⟨2044,by decide⟩) 123 (⟨2018391,3276800,by decide,by decide⟩ : ℚ) (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2044_valid endpointValue2045_valid endpointPass2044_10
theorem atomReplay2044 : Numerics.SpanFeatureBounds (atomOwner ⟨2044,by decide⟩) (atomSpan ⟨2044,by decide⟩) (atomLeft ⟨2044,by decide⟩) (atomRight ⟨2044,by decide⟩) := by
  have hs : atomSpan ⟨2044,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2044,by decide⟩ = (⟨2018391,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2044,by decide⟩ = (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2044_0_0j0
  · exact n2044_0_0j1
  · exact n2044_0_0j2
  · exact n2044_0_0j3
  · exact n2044_0_0j4
  · exact n2044_0_0j5
  · exact n2044_0_0j6
  · exact n2044_0_0j7
  · exact n2044_0_0j8
  · exact n2044_0_0j9
  · exact n2044_0_0j10
private theorem n2045_0_0j0 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t0
private theorem n2045_0_0j1 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t1
private theorem n2045_0_0j2 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t2
private theorem n2045_0_0j3 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t3
private theorem n2045_0_0j5 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t5
private theorem n2045_0_0j6 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2045_0_0v (fun _ => activeSpan123) n2045_0_0t6
private theorem n2045_0_0j7 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t7
private theorem n2045_0_0j8 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t8
private theorem n2045_0_0j9 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2045_0_0v (by simp) n2045_0_0t9
private theorem n2045_0_0j4 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2045_valid endpointValue2046_valid endpointPass2045_4
private theorem n2045_0_0j10 : SpanFeatureComponent (atomOwner ⟨2045,by decide⟩) 123 (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2045_valid endpointValue2046_valid endpointPass2045_10
theorem atomReplay2045 : Numerics.SpanFeatureBounds (atomOwner ⟨2045,by decide⟩) (atomSpan ⟨2045,by decide⟩) (atomLeft ⟨2045,by decide⟩) (atomRight ⟨2045,by decide⟩) := by
  have hs : atomSpan ⟨2045,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2045,by decide⟩ = (⟨27902595383,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2045,by decide⟩ = (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2045_0_0j0
  · exact n2045_0_0j1
  · exact n2045_0_0j2
  · exact n2045_0_0j3
  · exact n2045_0_0j4
  · exact n2045_0_0j5
  · exact n2045_0_0j6
  · exact n2045_0_0j7
  · exact n2045_0_0j8
  · exact n2045_0_0j9
  · exact n2045_0_0j10
private theorem n2046_0_0j0 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t0
private theorem n2046_0_0j1 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t1
private theorem n2046_0_0j2 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t2
private theorem n2046_0_0j3 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t3
private theorem n2046_0_0j5 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t5
private theorem n2046_0_0j6 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2046_0_0v (fun _ => activeSpan123) n2046_0_0t6
private theorem n2046_0_0j7 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t7
private theorem n2046_0_0j8 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t8
private theorem n2046_0_0j9 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2046_0_0v (by simp) n2046_0_0t9
private theorem n2046_0_0j4 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2046_valid endpointValue2047_valid endpointPass2046_4
private theorem n2046_0_0j10 : SpanFeatureComponent (atomOwner ⟨2046,by decide⟩) 123 (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2046_valid endpointValue2047_valid endpointPass2046_10
theorem atomReplay2046 : Numerics.SpanFeatureBounds (atomOwner ⟨2046,by decide⟩) (atomSpan ⟨2046,by decide⟩) (atomLeft ⟨2046,by decide⟩) (atomRight ⟨2046,by decide⟩) := by
  have hs : atomSpan ⟨2046,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2046,by decide⟩ = (⟨3487869323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2046,by decide⟩ = (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2046_0_0j0
  · exact n2046_0_0j1
  · exact n2046_0_0j2
  · exact n2046_0_0j3
  · exact n2046_0_0j4
  · exact n2046_0_0j5
  · exact n2046_0_0j6
  · exact n2046_0_0j7
  · exact n2046_0_0j8
  · exact n2046_0_0j9
  · exact n2046_0_0j10
private theorem n2047_0_0j0 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t0
private theorem n2047_0_0j1 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t1
private theorem n2047_0_0j2 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t2
private theorem n2047_0_0j3 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t3
private theorem n2047_0_0j5 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t5
private theorem n2047_0_0j6 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2047_0_0v (fun _ => activeSpan123) n2047_0_0t6
private theorem n2047_0_0j7 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t7
private theorem n2047_0_0j8 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t8
private theorem n2047_0_0j9 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2047_0_0v (by simp) n2047_0_0t9
private theorem n2047_0_0j4 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2047_valid endpointValue2048_valid endpointPass2047_4
private theorem n2047_0_0j10 : SpanFeatureComponent (atomOwner ⟨2047,by decide⟩) 123 (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) (⟨435994937,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2047_valid endpointValue2048_valid endpointPass2047_10
theorem atomReplay2047 : Numerics.SpanFeatureBounds (atomOwner ⟨2047,by decide⟩) (atomSpan ⟨2047,by decide⟩) (atomLeft ⟨2047,by decide⟩) (atomRight ⟨2047,by decide⟩) := by
  have hs : atomSpan ⟨2047,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2047,by decide⟩ = (⟨1033456103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2047,by decide⟩ = (⟨435994937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2047_0_0j0
  · exact n2047_0_0j1
  · exact n2047_0_0j2
  · exact n2047_0_0j3
  · exact n2047_0_0j4
  · exact n2047_0_0j5
  · exact n2047_0_0j6
  · exact n2047_0_0j7
  · exact n2047_0_0j8
  · exact n2047_0_0j9
  · exact n2047_0_0j10

theorem replayPart63 : CoversIndices AtomReplayed 2016 2048 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2016 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2016
  · intro h
    exact atomReplay2017
  · intro h
    exact atomReplay2018
  · intro h
    exact atomReplay2019
  · intro h
    exact atomReplay2020
  · intro h
    exact atomReplay2021
  · intro h
    exact atomReplay2022
  · intro h
    exact atomReplay2023
  · intro h
    exact atomReplay2024
  · intro h
    exact atomReplay2025
  · intro h
    exact atomReplay2026
  · intro h
    exact atomReplay2027
  · intro h
    exact atomReplay2028
  · intro h
    exact atomReplay2029
  · intro h
    exact atomReplay2030
  · intro h
    exact atomReplay2031
  · intro h
    exact atomReplay2032
  · intro h
    exact atomReplay2033
  · intro h
    exact atomReplay2034
  · intro h
    exact atomReplay2035
  · intro h
    exact atomReplay2036
  · intro h
    exact atomReplay2037
  · intro h
    exact atomReplay2038
  · intro h
    exact atomReplay2039
  · intro h
    exact atomReplay2040
  · intro h
    exact atomReplay2041
  · intro h
    exact atomReplay2042
  · intro h
    exact atomReplay2043
  · intro h
    exact atomReplay2044
  · intro h
    exact atomReplay2045
  · intro h
    exact atomReplay2046
  · intro h
    exact atomReplay2047
end Frankl.CertificateFeature
