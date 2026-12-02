import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part164
import Frankl.CertificateFeatureReplay.Part162
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5248_0_0j0 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t0
private theorem n5248_0_0j1 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t1
private theorem n5248_0_0j2 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t2
private theorem n5248_0_0j3 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t3
private theorem n5248_0_0j5 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t5
private theorem n5248_0_0j6 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5248_0_0v (fun _ => activeSpan128) n5248_0_0t6
private theorem n5248_0_0j7 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t7
private theorem n5248_0_0j8 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t8
private theorem n5248_0_0j9 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5248_0_0v (by simp) n5248_0_0t9
private theorem n5248_0_0j4 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5248_valid endpointValue5249_valid endpointPass5248_4
private theorem n5248_0_0j10 : SpanFeatureComponent (atomOwner ⟨5248,by decide⟩) 128 (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5248_valid endpointValue5249_valid endpointPass5248_10
theorem atomReplay5248 : Numerics.SpanFeatureBounds (atomOwner ⟨5248,by decide⟩) (atomSpan ⟨5248,by decide⟩) (atomLeft ⟨5248,by decide⟩) (atomRight ⟨5248,by decide⟩) := by
  have hs : atomSpan ⟨5248,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5248,by decide⟩ = (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5248,by decide⟩ = (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5248_0_0j0
  · exact n5248_0_0j1
  · exact n5248_0_0j2
  · exact n5248_0_0j3
  · exact n5248_0_0j4
  · exact n5248_0_0j5
  · exact n5248_0_0j6
  · exact n5248_0_0j7
  · exact n5248_0_0j8
  · exact n5248_0_0j9
  · exact n5248_0_0j10
private theorem n5249_0_0j0 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t0
private theorem n5249_0_0j1 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t1
private theorem n5249_0_0j2 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t2
private theorem n5249_0_0j3 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t3
private theorem n5249_0_0j5 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t5
private theorem n5249_0_0j6 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5249_0_0v (fun _ => activeSpan128) n5249_0_0t6
private theorem n5249_0_0j7 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t7
private theorem n5249_0_0j8 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t8
private theorem n5249_0_0j9 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5249_0_0v (by simp) n5249_0_0t9
private theorem n5249_0_0j4 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5249_valid endpointValue5250_valid endpointPass5249_4
private theorem n5249_0_0j10 : SpanFeatureComponent (atomOwner ⟨5249,by decide⟩) 128 (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5249_valid endpointValue5250_valid endpointPass5249_10
theorem atomReplay5249 : Numerics.SpanFeatureBounds (atomOwner ⟨5249,by decide⟩) (atomSpan ⟨5249,by decide⟩) (atomLeft ⟨5249,by decide⟩) (atomRight ⟨5249,by decide⟩) := by
  have hs : atomSpan ⟨5249,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5249,by decide⟩ = (⟨3641217211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5249,by decide⟩ = (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5249_0_0j0
  · exact n5249_0_0j1
  · exact n5249_0_0j2
  · exact n5249_0_0j3
  · exact n5249_0_0j4
  · exact n5249_0_0j5
  · exact n5249_0_0j6
  · exact n5249_0_0j7
  · exact n5249_0_0j8
  · exact n5249_0_0j9
  · exact n5249_0_0j10
private theorem n5250_0_0j0 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t0
private theorem n5250_0_0j1 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t1
private theorem n5250_0_0j2 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t2
private theorem n5250_0_0j3 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t3
private theorem n5250_0_0j5 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t5
private theorem n5250_0_0j6 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5250_0_0v (fun _ => activeSpan128) n5250_0_0t6
private theorem n5250_0_0j7 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t7
private theorem n5250_0_0j8 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t8
private theorem n5250_0_0j9 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5250_0_0v (by simp) n5250_0_0t9
private theorem n5250_0_0j4 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5250_valid endpointValue5251_valid endpointPass5250_4
private theorem n5250_0_0j10 : SpanFeatureComponent (atomOwner ⟨5250,by decide⟩) 128 (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) (⟨16857987,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5250_valid endpointValue5251_valid endpointPass5250_10
theorem atomReplay5250 : Numerics.SpanFeatureBounds (atomOwner ⟨5250,by decide⟩) (atomSpan ⟨5250,by decide⟩) (atomLeft ⟨5250,by decide⟩) (atomRight ⟨5250,by decide⟩) := by
  have hs : atomSpan ⟨5250,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5250,by decide⟩ = (⟨29130169789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5250,by decide⟩ = (⟨16857987,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5250_0_0j0
  · exact n5250_0_0j1
  · exact n5250_0_0j2
  · exact n5250_0_0j3
  · exact n5250_0_0j4
  · exact n5250_0_0j5
  · exact n5250_0_0j6
  · exact n5250_0_0j7
  · exact n5250_0_0j8
  · exact n5250_0_0j9
  · exact n5250_0_0j10
private theorem n5251_0_0j0 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t0
private theorem n5251_0_0j1 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t1
private theorem n5251_0_0j2 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t2
private theorem n5251_0_0j3 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t3
private theorem n5251_0_0j5 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t5
private theorem n5251_0_0j6 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5251_0_0v (fun _ => activeSpan128) n5251_0_0t6
private theorem n5251_0_0j7 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t7
private theorem n5251_0_0j8 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t8
private theorem n5251_0_0j9 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5251_0_0v (by simp) n5251_0_0t9
private theorem n5251_0_0j4 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5251_valid endpointValue5252_valid endpointPass5251_4
private theorem n5251_0_0j10 : SpanFeatureComponent (atomOwner ⟨5251,by decide⟩) 128 (⟨16857987,26214400,by decide,by decide⟩ : ℚ) (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5251_valid endpointValue5252_valid endpointPass5251_10
theorem atomReplay5251 : Numerics.SpanFeatureBounds (atomOwner ⟨5251,by decide⟩) (atomSpan ⟨5251,by decide⟩) (atomLeft ⟨5251,by decide⟩) (atomRight ⟨5251,by decide⟩) := by
  have hs : atomSpan ⟨5251,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5251,by decide⟩ = (⟨16857987,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5251,by decide⟩ = (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5251_0_0j0
  · exact n5251_0_0j1
  · exact n5251_0_0j2
  · exact n5251_0_0j3
  · exact n5251_0_0j4
  · exact n5251_0_0j5
  · exact n5251_0_0j6
  · exact n5251_0_0j7
  · exact n5251_0_0j8
  · exact n5251_0_0j9
  · exact n5251_0_0j10
private theorem n5252_0_0j0 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t0
private theorem n5252_0_0j1 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t1
private theorem n5252_0_0j2 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t2
private theorem n5252_0_0j3 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t3
private theorem n5252_0_0j5 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t5
private theorem n5252_0_0j6 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5252_0_0v (fun _ => activeSpan128) n5252_0_0t6
private theorem n5252_0_0j7 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t7
private theorem n5252_0_0j8 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t8
private theorem n5252_0_0j9 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5252_0_0v (by simp) n5252_0_0t9
private theorem n5252_0_0j4 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5252_valid endpointValue5253_valid endpointPass5252_4
private theorem n5252_0_0j10 : SpanFeatureComponent (atomOwner ⟨5252,by decide⟩) 128 (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5252_valid endpointValue5253_valid endpointPass5252_10
theorem atomReplay5252 : Numerics.SpanFeatureBounds (atomOwner ⟨5252,by decide⟩) (atomSpan ⟨5252,by decide⟩) (atomLeft ⟨5252,by decide⟩) (atomRight ⟨5252,by decide⟩) := by
  have hs : atomSpan ⟨5252,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5252,by decide⟩ = (⟨29131032923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5252,by decide⟩ = (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5252_0_0j0
  · exact n5252_0_0j1
  · exact n5252_0_0j2
  · exact n5252_0_0j3
  · exact n5252_0_0j4
  · exact n5252_0_0j5
  · exact n5252_0_0j6
  · exact n5252_0_0j7
  · exact n5252_0_0j8
  · exact n5252_0_0j9
  · exact n5252_0_0j10
private theorem n5253_0_0j0 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t0
private theorem n5253_0_0j1 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t1
private theorem n5253_0_0j2 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t2
private theorem n5253_0_0j3 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t3
private theorem n5253_0_0j5 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t5
private theorem n5253_0_0j6 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5253_0_0v (fun _ => activeSpan128) n5253_0_0t6
private theorem n5253_0_0j7 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t7
private theorem n5253_0_0j8 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t8
private theorem n5253_0_0j9 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5253_0_0v (by simp) n5253_0_0t9
private theorem n5253_0_0j4 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5253_valid endpointValue5254_valid endpointPass5253_4
private theorem n5253_0_0j10 : SpanFeatureComponent (atomOwner ⟨5253,by decide⟩) 128 (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5253_valid endpointValue5254_valid endpointPass5253_10
theorem atomReplay5253 : Numerics.SpanFeatureBounds (atomOwner ⟨5253,by decide⟩) (atomSpan ⟨5253,by decide⟩) (atomLeft ⟨5253,by decide⟩) (atomRight ⟨5253,by decide⟩) := by
  have hs : atomSpan ⟨5253,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5253,by decide⟩ = (⟨3641432993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5253,by decide⟩ = (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5253_0_0j0
  · exact n5253_0_0j1
  · exact n5253_0_0j2
  · exact n5253_0_0j3
  · exact n5253_0_0j4
  · exact n5253_0_0j5
  · exact n5253_0_0j6
  · exact n5253_0_0j7
  · exact n5253_0_0j8
  · exact n5253_0_0j9
  · exact n5253_0_0j10
private theorem n5254_0_0j0 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t0
private theorem n5254_0_0j1 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t1
private theorem n5254_0_0j2 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t2
private theorem n5254_0_0j3 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t3
private theorem n5254_0_0j5 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t5
private theorem n5254_0_0j6 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5254_0_0v (fun _ => activeSpan128) n5254_0_0t6
private theorem n5254_0_0j7 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t7
private theorem n5254_0_0j8 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t8
private theorem n5254_0_0j9 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5254_0_0v (by simp) n5254_0_0t9
private theorem n5254_0_0j4 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5254_valid endpointValue5255_valid endpointPass5254_4
private theorem n5254_0_0j10 : SpanFeatureComponent (atomOwner ⟨5254,by decide⟩) 128 (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) (⟨111131,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5254_valid endpointValue5255_valid endpointPass5254_10
theorem atomReplay5254 : Numerics.SpanFeatureBounds (atomOwner ⟨5254,by decide⟩) (atomSpan ⟨5254,by decide⟩) (atomLeft ⟨5254,by decide⟩) (atomRight ⟨5254,by decide⟩) := by
  have hs : atomSpan ⟨5254,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5254,by decide⟩ = (⟨1078959059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5254,by decide⟩ = (⟨111131,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5254_0_0j0
  · exact n5254_0_0j1
  · exact n5254_0_0j2
  · exact n5254_0_0j3
  · exact n5254_0_0j4
  · exact n5254_0_0j5
  · exact n5254_0_0j6
  · exact n5254_0_0j7
  · exact n5254_0_0j8
  · exact n5254_0_0j9
  · exact n5254_0_0j10
private theorem n5255_0_0j0 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t0
private theorem n5255_0_0j1 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t1
private theorem n5255_0_0j2 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t2
private theorem n5255_0_0j3 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t3
private theorem n5255_0_0j5 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t5
private theorem n5255_0_0j6 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5255_0_0v (fun _ => activeSpan128) n5255_0_0t6
private theorem n5255_0_0j7 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t7
private theorem n5255_0_0j8 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t8
private theorem n5255_0_0j9 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5255_0_0v (by simp) n5255_0_0t9
private theorem n5255_0_0j4 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5255_valid endpointValue5256_valid endpointPass5255_4
private theorem n5255_0_0j10 : SpanFeatureComponent (atomOwner ⟨5255,by decide⟩) 128 (⟨111131,172800,by decide,by decide⟩ : ℚ) (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5255_valid endpointValue5256_valid endpointPass5255_10
theorem atomReplay5255 : Numerics.SpanFeatureBounds (atomOwner ⟨5255,by decide⟩) (atomSpan ⟨5255,by decide⟩) (atomLeft ⟨5255,by decide⟩) (atomRight ⟨5255,by decide⟩) := by
  have hs : atomSpan ⟨5255,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5255,by decide⟩ = (⟨111131,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5255,by decide⟩ = (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5255_0_0j0
  · exact n5255_0_0j1
  · exact n5255_0_0j2
  · exact n5255_0_0j3
  · exact n5255_0_0j4
  · exact n5255_0_0j5
  · exact n5255_0_0j6
  · exact n5255_0_0j7
  · exact n5255_0_0j8
  · exact n5255_0_0j9
  · exact n5255_0_0j10
private theorem n5256_0_0j0 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t0
private theorem n5256_0_0j1 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t1
private theorem n5256_0_0j2 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t2
private theorem n5256_0_0j3 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t3
private theorem n5256_0_0j5 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t5
private theorem n5256_0_0j6 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5256_0_0v (fun _ => activeSpan128) n5256_0_0t6
private theorem n5256_0_0j7 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t7
private theorem n5256_0_0j8 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t8
private theorem n5256_0_0j9 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5256_0_0v (by simp) n5256_0_0t9
private theorem n5256_0_0j4 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5256_valid endpointValue5257_valid endpointPass5256_4
private theorem n5256_0_0j10 : SpanFeatureComponent (atomOwner ⟨5256,by decide⟩) 128 (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) (⟨134875853,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5256_valid endpointValue5257_valid endpointPass5256_10
theorem atomReplay5256 : Numerics.SpanFeatureBounds (atomOwner ⟨5256,by decide⟩) (atomSpan ⟨5256,by decide⟩) (atomLeft ⟨5256,by decide⟩) (atomRight ⟨5256,by decide⟩) := by
  have hs : atomSpan ⟨5256,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5256,by decide⟩ = (⟨29132754751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5256,by decide⟩ = (⟨134875853,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5256_0_0j0
  · exact n5256_0_0j1
  · exact n5256_0_0j2
  · exact n5256_0_0j3
  · exact n5256_0_0j4
  · exact n5256_0_0j5
  · exact n5256_0_0j6
  · exact n5256_0_0j7
  · exact n5256_0_0j8
  · exact n5256_0_0j9
  · exact n5256_0_0j10
private theorem n5257_0_0j0 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t0
private theorem n5257_0_0j1 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t1
private theorem n5257_0_0j2 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t2
private theorem n5257_0_0j3 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t3
private theorem n5257_0_0j5 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t5
private theorem n5257_0_0j6 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5257_0_0v (fun _ => activeSpan128) n5257_0_0t6
private theorem n5257_0_0j7 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t7
private theorem n5257_0_0j8 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t8
private theorem n5257_0_0j9 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5257_0_0v (by simp) n5257_0_0t9
private theorem n5257_0_0j4 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5257_valid endpointValue5258_valid endpointPass5257_4
private theorem n5257_0_0j10 : SpanFeatureComponent (atomOwner ⟨5257,by decide⟩) 128 (⟨134875853,209715200,by decide,by decide⟩ : ℚ) (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5257_valid endpointValue5258_valid endpointPass5257_10
theorem atomReplay5257 : Numerics.SpanFeatureBounds (atomOwner ⟨5257,by decide⟩) (atomSpan ⟨5257,by decide⟩) (atomLeft ⟨5257,by decide⟩) (atomRight ⟨5257,by decide⟩) := by
  have hs : atomSpan ⟨5257,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5257,by decide⟩ = (⟨134875853,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5257,by decide⟩ = (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5257_0_0j0
  · exact n5257_0_0j1
  · exact n5257_0_0j2
  · exact n5257_0_0j3
  · exact n5257_0_0j4
  · exact n5257_0_0j5
  · exact n5257_0_0j6
  · exact n5257_0_0j7
  · exact n5257_0_0j8
  · exact n5257_0_0j9
  · exact n5257_0_0j10
private theorem n5258_0_0j0 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t0
private theorem n5258_0_0j1 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t1
private theorem n5258_0_0j2 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t2
private theorem n5258_0_0j3 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t3
private theorem n5258_0_0j5 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t5
private theorem n5258_0_0j6 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5258_0_0v (fun _ => activeSpan128) n5258_0_0t6
private theorem n5258_0_0j7 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t7
private theorem n5258_0_0j8 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t8
private theorem n5258_0_0j9 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5258_0_0v (by simp) n5258_0_0t9
private theorem n5258_0_0j4 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5258_valid endpointValue5259_valid endpointPass5258_4
private theorem n5258_0_0j10 : SpanFeatureComponent (atomOwner ⟨5258,by decide⟩) 128 (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) (⟨455219407,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5258_valid endpointValue5259_valid endpointPass5258_10
theorem atomReplay5258 : Numerics.SpanFeatureBounds (atomOwner ⟨5258,by decide⟩) (atomSpan ⟨5258,by decide⟩) (atomLeft ⟨5258,by decide⟩) (atomRight ⟨5258,by decide⟩) := by
  have hs : atomSpan ⟨5258,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5258,by decide⟩ = (⟨29133613349,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5258,by decide⟩ = (⟨455219407,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5258_0_0j0
  · exact n5258_0_0j1
  · exact n5258_0_0j2
  · exact n5258_0_0j3
  · exact n5258_0_0j4
  · exact n5258_0_0j5
  · exact n5258_0_0j6
  · exact n5258_0_0j7
  · exact n5258_0_0j8
  · exact n5258_0_0j9
  · exact n5258_0_0j10
private theorem n5259_0_0j0 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t0
private theorem n5259_0_0j1 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t1
private theorem n5259_0_0j2 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t2
private theorem n5259_0_0j3 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t3
private theorem n5259_0_0j5 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t5
private theorem n5259_0_0j6 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5259_0_0v (fun _ => activeSpan128) n5259_0_0t6
private theorem n5259_0_0j7 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t7
private theorem n5259_0_0j8 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t8
private theorem n5259_0_0j9 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5259_0_0v (by simp) n5259_0_0t9
private theorem n5259_0_0j4 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5259_valid endpointValue5260_valid endpointPass5259_4
private theorem n5259_0_0j10 : SpanFeatureComponent (atomOwner ⟨5259,by decide⟩) 128 (⟨455219407,707788800,by decide,by decide⟩ : ℚ) (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5259_valid endpointValue5260_valid endpointPass5259_10
theorem atomReplay5259 : Numerics.SpanFeatureBounds (atomOwner ⟨5259,by decide⟩) (atomSpan ⟨5259,by decide⟩) (atomLeft ⟨5259,by decide⟩) (atomRight ⟨5259,by decide⟩) := by
  have hs : atomSpan ⟨5259,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5259,by decide⟩ = (⟨455219407,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5259,by decide⟩ = (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5259_0_0j0
  · exact n5259_0_0j1
  · exact n5259_0_0j2
  · exact n5259_0_0j3
  · exact n5259_0_0j4
  · exact n5259_0_0j5
  · exact n5259_0_0j6
  · exact n5259_0_0j7
  · exact n5259_0_0j8
  · exact n5259_0_0j9
  · exact n5259_0_0j10
private theorem n5260_0_0j0 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t0
private theorem n5260_0_0j1 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t1
private theorem n5260_0_0j2 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t2
private theorem n5260_0_0j3 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t3
private theorem n5260_0_0j5 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t5
private theorem n5260_0_0j6 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5260_0_0v (fun _ => activeSpan128) n5260_0_0t6
private theorem n5260_0_0j7 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t7
private theorem n5260_0_0j8 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t8
private theorem n5260_0_0j9 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5260_0_0v (by simp) n5260_0_0t9
private theorem n5260_0_0j4 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5260_valid endpointValue5261_valid endpointPass5260_4
private theorem n5260_0_0j10 : SpanFeatureComponent (atomOwner ⟨5260,by decide⟩) 128 (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5260_valid endpointValue5261_valid endpointPass5260_10
theorem atomReplay5260 : Numerics.SpanFeatureBounds (atomOwner ⟨5260,by decide⟩) (atomSpan ⟨5260,by decide⟩) (atomLeft ⟨5260,by decide⟩) (atomRight ⟨5260,by decide⟩) := by
  have hs : atomSpan ⟨5260,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5260,by decide⟩ = (⟨1079054457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5260,by decide⟩ = (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5260_0_0j0
  · exact n5260_0_0j1
  · exact n5260_0_0j2
  · exact n5260_0_0j3
  · exact n5260_0_0j4
  · exact n5260_0_0j5
  · exact n5260_0_0j6
  · exact n5260_0_0j7
  · exact n5260_0_0j8
  · exact n5260_0_0j9
  · exact n5260_0_0j10
private theorem n5261_0_0j0 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t0
private theorem n5261_0_0j1 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t1
private theorem n5261_0_0j2 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t2
private theorem n5261_0_0j3 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t3
private theorem n5261_0_0j5 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t5
private theorem n5261_0_0j6 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5261_0_0v (fun _ => activeSpan128) n5261_0_0t6
private theorem n5261_0_0j7 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t7
private theorem n5261_0_0j8 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t8
private theorem n5261_0_0j9 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5261_0_0v (by simp) n5261_0_0t9
private theorem n5261_0_0j4 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5261_valid endpointValue5262_valid endpointPass5261_4
private theorem n5261_0_0j10 : SpanFeatureComponent (atomOwner ⟨5261,by decide⟩) 128 (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5261_valid endpointValue5262_valid endpointPass5261_10
theorem atomReplay5261 : Numerics.SpanFeatureBounds (atomOwner ⟨5261,by decide⟩) (atomSpan ⟨5261,by decide⟩) (atomLeft ⟨5261,by decide⟩) (atomRight ⟨5261,by decide⟩) := by
  have hs : atomSpan ⟨5261,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5261,by decide⟩ = (⟨3641862277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5261,by decide⟩ = (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5261_0_0j0
  · exact n5261_0_0j1
  · exact n5261_0_0j2
  · exact n5261_0_0j3
  · exact n5261_0_0j4
  · exact n5261_0_0j5
  · exact n5261_0_0j6
  · exact n5261_0_0j7
  · exact n5261_0_0j8
  · exact n5261_0_0j9
  · exact n5261_0_0j10
private theorem n5262_0_0j0 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t0
private theorem n5262_0_0j1 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t1
private theorem n5262_0_0j2 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t2
private theorem n5262_0_0j3 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t3
private theorem n5262_0_0j5 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t5
private theorem n5262_0_0j6 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5262_0_0v (fun _ => activeSpan128) n5262_0_0t6
private theorem n5262_0_0j7 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t7
private theorem n5262_0_0j8 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t8
private theorem n5262_0_0j9 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5262_0_0v (by simp) n5262_0_0t9
private theorem n5262_0_0j4 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5262_valid endpointValue5263_valid endpointPass5262_4
private theorem n5262_0_0j10 : SpanFeatureComponent (atomOwner ⟨5262,by decide⟩) 128 (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) (⟨2107621,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5262_valid endpointValue5263_valid endpointPass5262_10
theorem atomReplay5262 : Numerics.SpanFeatureBounds (atomOwner ⟨5262,by decide⟩) (atomSpan ⟨5262,by decide⟩) (atomLeft ⟨5262,by decide⟩) (atomRight ⟨5262,by decide⟩) := by
  have hs : atomSpan ⟨5262,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5262,by decide⟩ = (⟨29135325673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5262,by decide⟩ = (⟨2107621,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5262_0_0j0
  · exact n5262_0_0j1
  · exact n5262_0_0j2
  · exact n5262_0_0j3
  · exact n5262_0_0j4
  · exact n5262_0_0j5
  · exact n5262_0_0j6
  · exact n5262_0_0j7
  · exact n5262_0_0j8
  · exact n5262_0_0j9
  · exact n5262_0_0j10
private theorem n5263_0_0j0 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t0
private theorem n5263_0_0j1 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t1
private theorem n5263_0_0j2 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t2
private theorem n5263_0_0j3 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t3
private theorem n5263_0_0j5 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t5
private theorem n5263_0_0j6 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5263_0_0v (fun _ => activeSpan128) n5263_0_0t6
private theorem n5263_0_0j7 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t7
private theorem n5263_0_0j8 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t8
private theorem n5263_0_0j9 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5263_0_0v (by simp) n5263_0_0t9
private theorem n5263_0_0j4 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5263_valid endpointValue5264_valid endpointPass5263_4
private theorem n5263_0_0j10 : SpanFeatureComponent (atomOwner ⟨5263,by decide⟩) 128 (⟨2107621,3276800,by decide,by decide⟩ : ℚ) (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5263_valid endpointValue5264_valid endpointPass5263_10
theorem atomReplay5263 : Numerics.SpanFeatureBounds (atomOwner ⟨5263,by decide⟩) (atomSpan ⟨5263,by decide⟩) (atomLeft ⟨5263,by decide⟩) (atomRight ⟨5263,by decide⟩) := by
  have hs : atomSpan ⟨5263,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5263,by decide⟩ = (⟨2107621,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5263,by decide⟩ = (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5263_0_0j0
  · exact n5263_0_0j1
  · exact n5263_0_0j2
  · exact n5263_0_0j3
  · exact n5263_0_0j4
  · exact n5263_0_0j5
  · exact n5263_0_0j6
  · exact n5263_0_0j7
  · exact n5263_0_0j8
  · exact n5263_0_0j9
  · exact n5263_0_0j10
private theorem n5264_0_0j0 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t0
private theorem n5264_0_0j1 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t1
private theorem n5264_0_0j2 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t2
private theorem n5264_0_0j3 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t3
private theorem n5264_0_0j5 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t5
private theorem n5264_0_0j6 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5264_0_0v (fun _ => activeSpan128) n5264_0_0t6
private theorem n5264_0_0j7 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t7
private theorem n5264_0_0j8 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t8
private theorem n5264_0_0j9 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5264_0_0v (by simp) n5264_0_0t9
private theorem n5264_0_0j4 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5264_valid endpointValue5265_valid endpointPass5264_4
private theorem n5264_0_0j10 : SpanFeatureComponent (atomOwner ⟨5264,by decide⟩) 128 (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5264_valid endpointValue5265_valid endpointPass5264_10
theorem atomReplay5264 : Numerics.SpanFeatureBounds (atomOwner ⟨5264,by decide⟩) (atomSpan ⟨5264,by decide⟩) (atomLeft ⟨5264,by decide⟩) (atomRight ⟨5264,by decide⟩) := by
  have hs : atomSpan ⟨5264,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5264,by decide⟩ = (⟨29136179303,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5264,by decide⟩ = (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5264_0_0j0
  · exact n5264_0_0j1
  · exact n5264_0_0j2
  · exact n5264_0_0j3
  · exact n5264_0_0j4
  · exact n5264_0_0j5
  · exact n5264_0_0j6
  · exact n5264_0_0j7
  · exact n5264_0_0j8
  · exact n5264_0_0j9
  · exact n5264_0_0j10
private theorem n5265_0_0j0 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t0
private theorem n5265_0_0j1 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t1
private theorem n5265_0_0j2 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t2
private theorem n5265_0_0j3 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t3
private theorem n5265_0_0j5 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t5
private theorem n5265_0_0j6 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5265_0_0v (fun _ => activeSpan128) n5265_0_0t6
private theorem n5265_0_0j7 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t7
private theorem n5265_0_0j8 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t8
private theorem n5265_0_0j9 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5265_0_0v (by simp) n5265_0_0t9
private theorem n5265_0_0j4 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5265_valid endpointValue5266_valid endpointPass5265_4
private theorem n5265_0_0j10 : SpanFeatureComponent (atomOwner ⟨5265,by decide⟩) 128 (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5265_valid endpointValue5266_valid endpointPass5265_10
theorem atomReplay5265 : Numerics.SpanFeatureBounds (atomOwner ⟨5265,by decide⟩) (atomSpan ⟨5265,by decide⟩) (atomLeft ⟨5265,by decide⟩) (atomRight ⟨5265,by decide⟩) := by
  have hs : atomSpan ⟨5265,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5265,by decide⟩ = (⟨3642075683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5265,by decide⟩ = (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5265_0_0j0
  · exact n5265_0_0j1
  · exact n5265_0_0j2
  · exact n5265_0_0j3
  · exact n5265_0_0j4
  · exact n5265_0_0j5
  · exact n5265_0_0j6
  · exact n5265_0_0j7
  · exact n5265_0_0j8
  · exact n5265_0_0j9
  · exact n5265_0_0j10
private theorem n5266_0_0j0 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t0
private theorem n5266_0_0j1 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t1
private theorem n5266_0_0j2 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t2
private theorem n5266_0_0j3 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t3
private theorem n5266_0_0j5 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t5
private theorem n5266_0_0j6 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5266_0_0v (fun _ => activeSpan128) n5266_0_0t6
private theorem n5266_0_0j7 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t7
private theorem n5266_0_0j8 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t8
private theorem n5266_0_0j9 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5266_0_0v (by simp) n5266_0_0t9
private theorem n5266_0_0j4 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5266_valid endpointValue5267_valid endpointPass5266_4
private theorem n5266_0_0j10 : SpanFeatureComponent (atomOwner ⟨5266,by decide⟩) 128 (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) (⟨455272757,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5266_valid endpointValue5267_valid endpointPass5266_10
theorem atomReplay5266 : Numerics.SpanFeatureBounds (atomOwner ⟨5266,by decide⟩) (atomSpan ⟨5266,by decide⟩) (atomLeft ⟨5266,by decide⟩) (atomRight ⟨5266,by decide⟩) := by
  have hs : atomSpan ⟨5266,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5266,by decide⟩ = (⟨1079149303,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5266,by decide⟩ = (⟨455272757,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5266_0_0j0
  · exact n5266_0_0j1
  · exact n5266_0_0j2
  · exact n5266_0_0j3
  · exact n5266_0_0j4
  · exact n5266_0_0j5
  · exact n5266_0_0j6
  · exact n5266_0_0j7
  · exact n5266_0_0j8
  · exact n5266_0_0j9
  · exact n5266_0_0j10
private theorem n5267_0_0j0 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t0
private theorem n5267_0_0j1 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t1
private theorem n5267_0_0j2 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t2
private theorem n5267_0_0j3 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t3
private theorem n5267_0_0j5 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t5
private theorem n5267_0_0j6 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5267_0_0v (fun _ => activeSpan128) n5267_0_0t6
private theorem n5267_0_0j7 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t7
private theorem n5267_0_0j8 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t8
private theorem n5267_0_0j9 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5267_0_0v (by simp) n5267_0_0t9
private theorem n5267_0_0j4 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5267_valid endpointValue5268_valid endpointPass5267_4
private theorem n5267_0_0j10 : SpanFeatureComponent (atomOwner ⟨5267,by decide⟩) 128 (⟨455272757,707788800,by decide,by decide⟩ : ℚ) (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5267_valid endpointValue5268_valid endpointPass5267_10
theorem atomReplay5267 : Numerics.SpanFeatureBounds (atomOwner ⟨5267,by decide⟩) (atomSpan ⟨5267,by decide⟩) (atomLeft ⟨5267,by decide⟩) (atomRight ⟨5267,by decide⟩) := by
  have hs : atomSpan ⟨5267,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5267,by decide⟩ = (⟨455272757,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5267,by decide⟩ = (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5267_0_0j0
  · exact n5267_0_0j1
  · exact n5267_0_0j2
  · exact n5267_0_0j3
  · exact n5267_0_0j4
  · exact n5267_0_0j5
  · exact n5267_0_0j6
  · exact n5267_0_0j7
  · exact n5267_0_0j8
  · exact n5267_0_0j9
  · exact n5267_0_0j10
private theorem n5268_0_0j0 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t0
private theorem n5268_0_0j1 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t1
private theorem n5268_0_0j2 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t2
private theorem n5268_0_0j3 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t3
private theorem n5268_0_0j5 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t5
private theorem n5268_0_0j6 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5268_0_0v (fun _ => activeSpan128) n5268_0_0t6
private theorem n5268_0_0j7 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t7
private theorem n5268_0_0j8 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t8
private theorem n5268_0_0j9 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5268_0_0v (by simp) n5268_0_0t9
private theorem n5268_0_0j4 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5268_valid endpointValue5269_valid endpointPass5268_4
private theorem n5268_0_0j10 : SpanFeatureComponent (atomOwner ⟨5268,by decide⟩) 128 (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) (⟨134899563,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5268_valid endpointValue5269_valid endpointPass5268_10
theorem atomReplay5268 : Numerics.SpanFeatureBounds (atomOwner ⟨5268,by decide⟩) (atomSpan ⟨5268,by decide⟩) (atomLeft ⟨5268,by decide⟩) (atomRight ⟨5268,by decide⟩) := by
  have hs : atomSpan ⟨5268,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5268,by decide⟩ = (⟨29137881259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5268,by decide⟩ = (⟨134899563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5268_0_0j0
  · exact n5268_0_0j1
  · exact n5268_0_0j2
  · exact n5268_0_0j3
  · exact n5268_0_0j4
  · exact n5268_0_0j5
  · exact n5268_0_0j6
  · exact n5268_0_0j7
  · exact n5268_0_0j8
  · exact n5268_0_0j9
  · exact n5268_0_0j10
private theorem n5269_0_0j0 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t0
private theorem n5269_0_0j1 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t1
private theorem n5269_0_0j2 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t2
private theorem n5269_0_0j3 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t3
private theorem n5269_0_0j5 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t5
private theorem n5269_0_0j6 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5269_0_0v (fun _ => activeSpan128) n5269_0_0t6
private theorem n5269_0_0j7 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t7
private theorem n5269_0_0j8 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t8
private theorem n5269_0_0j9 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5269_0_0v (by simp) n5269_0_0t9
private theorem n5269_0_0j4 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5269_valid endpointValue5270_valid endpointPass5269_4
private theorem n5269_0_0j10 : SpanFeatureComponent (atomOwner ⟨5269,by decide⟩) 128 (⟨134899563,209715200,by decide,by decide⟩ : ℚ) (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5269_valid endpointValue5270_valid endpointPass5269_10
theorem atomReplay5269 : Numerics.SpanFeatureBounds (atomOwner ⟨5269,by decide⟩) (atomSpan ⟨5269,by decide⟩) (atomLeft ⟨5269,by decide⟩) (atomRight ⟨5269,by decide⟩) := by
  have hs : atomSpan ⟨5269,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5269,by decide⟩ = (⟨134899563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5269,by decide⟩ = (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5269_0_0j0
  · exact n5269_0_0j1
  · exact n5269_0_0j2
  · exact n5269_0_0j3
  · exact n5269_0_0j4
  · exact n5269_0_0j5
  · exact n5269_0_0j6
  · exact n5269_0_0j7
  · exact n5269_0_0j8
  · exact n5269_0_0j9
  · exact n5269_0_0j10
private theorem n5270_0_0j0 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t0
private theorem n5270_0_0j1 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t1
private theorem n5270_0_0j2 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t2
private theorem n5270_0_0j3 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t3
private theorem n5270_0_0j5 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t5
private theorem n5270_0_0j6 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5270_0_0v (fun _ => activeSpan128) n5270_0_0t6
private theorem n5270_0_0j7 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t7
private theorem n5270_0_0j8 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t8
private theorem n5270_0_0j9 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5270_0_0v (by simp) n5270_0_0t9
private theorem n5270_0_0j4 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5270_valid endpointValue5271_valid endpointPass5270_4
private theorem n5270_0_0j10 : SpanFeatureComponent (atomOwner ⟨5270,by decide⟩) 128 (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) (⟨7114051,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5270_valid endpointValue5271_valid endpointPass5270_10
theorem atomReplay5270 : Numerics.SpanFeatureBounds (atomOwner ⟨5270,by decide⟩) (atomSpan ⟨5270,by decide⟩) (atomLeft ⟨5270,by decide⟩) (atomRight ⟨5270,by decide⟩) := by
  have hs : atomSpan ⟨5270,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5270,by decide⟩ = (⟨29138729489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5270,by decide⟩ = (⟨7114051,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5270_0_0j0
  · exact n5270_0_0j1
  · exact n5270_0_0j2
  · exact n5270_0_0j3
  · exact n5270_0_0j4
  · exact n5270_0_0j5
  · exact n5270_0_0j6
  · exact n5270_0_0j7
  · exact n5270_0_0j8
  · exact n5270_0_0j9
  · exact n5270_0_0j10
private theorem n5271_0_0j0 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t0
private theorem n5271_0_0j1 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t1
private theorem n5271_0_0j2 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t2
private theorem n5271_0_0j3 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t3
private theorem n5271_0_0j5 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t5
private theorem n5271_0_0j6 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5271_0_0v (fun _ => activeSpan128) n5271_0_0t6
private theorem n5271_0_0j7 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t7
private theorem n5271_0_0j8 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t8
private theorem n5271_0_0j9 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5271_0_0v (by simp) n5271_0_0t9
private theorem n5271_0_0j4 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5271_valid endpointValue5272_valid endpointPass5271_4
private theorem n5271_0_0j10 : SpanFeatureComponent (atomOwner ⟨5271,by decide⟩) 128 (⟨7114051,11059200,by decide,by decide⟩ : ℚ) (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5271_valid endpointValue5272_valid endpointPass5271_10
theorem atomReplay5271 : Numerics.SpanFeatureBounds (atomOwner ⟨5271,by decide⟩) (atomSpan ⟨5271,by decide⟩) (atomLeft ⟨5271,by decide⟩) (atomRight ⟨5271,by decide⟩) := by
  have hs : atomSpan ⟨5271,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5271,by decide⟩ = (⟨7114051,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5271,by decide⟩ = (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5271_0_0j0
  · exact n5271_0_0j1
  · exact n5271_0_0j2
  · exact n5271_0_0j3
  · exact n5271_0_0j4
  · exact n5271_0_0j5
  · exact n5271_0_0j6
  · exact n5271_0_0j7
  · exact n5271_0_0j8
  · exact n5271_0_0j9
  · exact n5271_0_0j10
private theorem n5272_0_0j0 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t0
private theorem n5272_0_0j1 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t1
private theorem n5272_0_0j2 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t2
private theorem n5272_0_0j3 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t3
private theorem n5272_0_0j5 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t5
private theorem n5272_0_0j6 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5272_0_0v (fun _ => activeSpan128) n5272_0_0t6
private theorem n5272_0_0j7 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t7
private theorem n5272_0_0j8 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t8
private theorem n5272_0_0j9 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5272_0_0v (by simp) n5272_0_0t9
private theorem n5272_0_0j4 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5272_valid endpointValue5273_valid endpointPass5272_4
private theorem n5272_0_0j10 : SpanFeatureComponent (atomOwner ⟨5272,by decide⟩) 128 (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5272_valid endpointValue5273_valid endpointPass5272_10
theorem atomReplay5272 : Numerics.SpanFeatureBounds (atomOwner ⟨5272,by decide⟩) (atomSpan ⟨5272,by decide⟩) (atomLeft ⟨5272,by decide⟩) (atomRight ⟨5272,by decide⟩) := by
  have hs : atomSpan ⟨5272,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5272,by decide⟩ = (⟨1079243549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5272,by decide⟩ = (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5272_0_0j0
  · exact n5272_0_0j1
  · exact n5272_0_0j2
  · exact n5272_0_0j3
  · exact n5272_0_0j4
  · exact n5272_0_0j5
  · exact n5272_0_0j6
  · exact n5272_0_0j7
  · exact n5272_0_0j8
  · exact n5272_0_0j9
  · exact n5272_0_0j10
private theorem n5273_0_0j0 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t0
private theorem n5273_0_0j1 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t1
private theorem n5273_0_0j2 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t2
private theorem n5273_0_0j3 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t3
private theorem n5273_0_0j5 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t5
private theorem n5273_0_0j6 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5273_0_0v (fun _ => activeSpan128) n5273_0_0t6
private theorem n5273_0_0j7 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t7
private theorem n5273_0_0j8 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t8
private theorem n5273_0_0j9 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5273_0_0v (by simp) n5273_0_0t9
private theorem n5273_0_0j4 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5273_valid endpointValue5274_valid endpointPass5273_4
private theorem n5273_0_0j10 : SpanFeatureComponent (atomOwner ⟨5273,by decide⟩) 128 (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5273_valid endpointValue5274_valid endpointPass5273_10
theorem atomReplay5273 : Numerics.SpanFeatureBounds (atomOwner ⟨5273,by decide⟩) (atomSpan ⟨5273,by decide⟩) (atomLeft ⟨5273,by decide⟩) (atomRight ⟨5273,by decide⟩) := by
  have hs : atomSpan ⟨5273,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5273,by decide⟩ = (⟨3642499783,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5273,by decide⟩ = (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5273_0_0j0
  · exact n5273_0_0j1
  · exact n5273_0_0j2
  · exact n5273_0_0j3
  · exact n5273_0_0j4
  · exact n5273_0_0j5
  · exact n5273_0_0j6
  · exact n5273_0_0j7
  · exact n5273_0_0j8
  · exact n5273_0_0j9
  · exact n5273_0_0j10
private theorem n5274_0_0j0 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t0
private theorem n5274_0_0j1 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t1
private theorem n5274_0_0j2 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t2
private theorem n5274_0_0j3 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t3
private theorem n5274_0_0j5 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t5
private theorem n5274_0_0j6 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5274_0_0v (fun _ => activeSpan128) n5274_0_0t6
private theorem n5274_0_0j7 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t7
private theorem n5274_0_0j8 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t8
private theorem n5274_0_0j9 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5274_0_0v (by simp) n5274_0_0t9
private theorem n5274_0_0j4 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5274_valid endpointValue5275_valid endpointPass5274_4
private theorem n5274_0_0j10 : SpanFeatureComponent (atomOwner ⟨5274,by decide⟩) 128 (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) (⟨16863913,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5274_valid endpointValue5275_valid endpointPass5274_10
theorem atomReplay5274 : Numerics.SpanFeatureBounds (atomOwner ⟨5274,by decide⟩) (atomSpan ⟨5274,by decide⟩) (atomLeft ⟨5274,by decide⟩) (atomRight ⟨5274,by decide⟩) := by
  have hs : atomSpan ⟨5274,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5274,by decide⟩ = (⟨29140420213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5274,by decide⟩ = (⟨16863913,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5274_0_0j0
  · exact n5274_0_0j1
  · exact n5274_0_0j2
  · exact n5274_0_0j3
  · exact n5274_0_0j4
  · exact n5274_0_0j5
  · exact n5274_0_0j6
  · exact n5274_0_0j7
  · exact n5274_0_0j8
  · exact n5274_0_0j9
  · exact n5274_0_0j10
private theorem n5275_0_0j0 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t0
private theorem n5275_0_0j1 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t1
private theorem n5275_0_0j2 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t2
private theorem n5275_0_0j3 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t3
private theorem n5275_0_0j5 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t5
private theorem n5275_0_0j6 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5275_0_0v (fun _ => activeSpan128) n5275_0_0t6
private theorem n5275_0_0j7 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t7
private theorem n5275_0_0j8 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t8
private theorem n5275_0_0j9 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5275_0_0v (by simp) n5275_0_0t9
private theorem n5275_0_0j4 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5275_valid endpointValue5276_valid endpointPass5275_4
private theorem n5275_0_0j10 : SpanFeatureComponent (atomOwner ⟨5275,by decide⟩) 128 (⟨16863913,26214400,by decide,by decide⟩ : ℚ) (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5275_valid endpointValue5276_valid endpointPass5275_10
theorem atomReplay5275 : Numerics.SpanFeatureBounds (atomOwner ⟨5275,by decide⟩) (atomSpan ⟨5275,by decide⟩) (atomLeft ⟨5275,by decide⟩) (atomRight ⟨5275,by decide⟩) := by
  have hs : atomSpan ⟨5275,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5275,by decide⟩ = (⟨16863913,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5275,by decide⟩ = (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5275_0_0j0
  · exact n5275_0_0j1
  · exact n5275_0_0j2
  · exact n5275_0_0j3
  · exact n5275_0_0j4
  · exact n5275_0_0j5
  · exact n5275_0_0j6
  · exact n5275_0_0j7
  · exact n5275_0_0j8
  · exact n5275_0_0j9
  · exact n5275_0_0j10
private theorem n5276_0_0j0 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t0
private theorem n5276_0_0j1 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t1
private theorem n5276_0_0j2 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t2
private theorem n5276_0_0j3 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t3
private theorem n5276_0_0j5 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t5
private theorem n5276_0_0j6 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5276_0_0v (fun _ => activeSpan128) n5276_0_0t6
private theorem n5276_0_0j7 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t7
private theorem n5276_0_0j8 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t8
private theorem n5276_0_0j9 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5276_0_0v (by simp) n5276_0_0t9
private theorem n5276_0_0j4 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5276_valid endpointValue5277_valid endpointPass5276_4
private theorem n5276_0_0j10 : SpanFeatureComponent (atomOwner ⟨5276,by decide⟩) 128 (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5276_valid endpointValue5277_valid endpointPass5276_10
theorem atomReplay5276 : Numerics.SpanFeatureBounds (atomOwner ⟨5276,by decide⟩) (atomSpan ⟨5276,by decide⟩) (atomLeft ⟨5276,by decide⟩) (atomRight ⟨5276,by decide⟩) := by
  have hs : atomSpan ⟨5276,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5276,by decide⟩ = (⟨29141262611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5276,by decide⟩ = (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5276_0_0j0
  · exact n5276_0_0j1
  · exact n5276_0_0j2
  · exact n5276_0_0j3
  · exact n5276_0_0j4
  · exact n5276_0_0j5
  · exact n5276_0_0j6
  · exact n5276_0_0j7
  · exact n5276_0_0j8
  · exact n5276_0_0j9
  · exact n5276_0_0j10
private theorem n5277_0_0j0 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t0
private theorem n5277_0_0j1 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t1
private theorem n5277_0_0j2 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t2
private theorem n5277_0_0j3 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t3
private theorem n5277_0_0j5 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t5
private theorem n5277_0_0j6 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5277_0_0v (fun _ => activeSpan128) n5277_0_0t6
private theorem n5277_0_0j7 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t7
private theorem n5277_0_0j8 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t8
private theorem n5277_0_0j9 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5277_0_0v (by simp) n5277_0_0t9
private theorem n5277_0_0j4 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5277_valid endpointValue5278_valid endpointPass5277_4
private theorem n5277_0_0j10 : SpanFeatureComponent (atomOwner ⟨5277,by decide⟩) 128 (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5277_valid endpointValue5278_valid endpointPass5277_10
theorem atomReplay5277 : Numerics.SpanFeatureBounds (atomOwner ⟨5277,by decide⟩) (atomSpan ⟨5277,by decide⟩) (atomLeft ⟨5277,by decide⟩) (atomRight ⟨5277,by decide⟩) := by
  have hs : atomSpan ⟨5277,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5277,by decide⟩ = (⟨3642710381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5277,by decide⟩ = (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5277_0_0j0
  · exact n5277_0_0j1
  · exact n5277_0_0j2
  · exact n5277_0_0j3
  · exact n5277_0_0j4
  · exact n5277_0_0j5
  · exact n5277_0_0j6
  · exact n5277_0_0j7
  · exact n5277_0_0j8
  · exact n5277_0_0j9
  · exact n5277_0_0j10
private theorem n5278_0_0j0 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t0
private theorem n5278_0_0j1 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t1
private theorem n5278_0_0j2 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t2
private theorem n5278_0_0j3 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t3
private theorem n5278_0_0j5 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t5
private theorem n5278_0_0j6 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5278_0_0v (fun _ => activeSpan128) n5278_0_0t6
private theorem n5278_0_0j7 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t7
private theorem n5278_0_0j8 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t8
private theorem n5278_0_0j9 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5278_0_0v (by simp) n5278_0_0t9
private theorem n5278_0_0j4 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5278_valid endpointValue5279_valid endpointPass5278_4
private theorem n5278_0_0j10 : SpanFeatureComponent (atomOwner ⟨5278,by decide⟩) 128 (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) (⟨56918989,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5278_valid endpointValue5279_valid endpointPass5278_10
theorem atomReplay5278 : Numerics.SpanFeatureBounds (atomOwner ⟨5278,by decide⟩) (atomSpan ⟨5278,by decide⟩) (atomLeft ⟨5278,by decide⟩) (atomRight ⟨5278,by decide⟩) := by
  have hs : atomSpan ⟨5278,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5278,by decide⟩ = (⟨1079337147,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5278,by decide⟩ = (⟨56918989,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5278_0_0j0
  · exact n5278_0_0j1
  · exact n5278_0_0j2
  · exact n5278_0_0j3
  · exact n5278_0_0j4
  · exact n5278_0_0j5
  · exact n5278_0_0j6
  · exact n5278_0_0j7
  · exact n5278_0_0j8
  · exact n5278_0_0j9
  · exact n5278_0_0j10
private theorem n5279_0_0j0 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t0
private theorem n5279_0_0j1 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t1
private theorem n5279_0_0j2 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t2
private theorem n5279_0_0j3 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t3
private theorem n5279_0_0j5 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t5
private theorem n5279_0_0j6 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5279_0_0v (fun _ => activeSpan128) n5279_0_0t6
private theorem n5279_0_0j7 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t7
private theorem n5279_0_0j8 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t8
private theorem n5279_0_0j9 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5279_0_0v (by simp) n5279_0_0t9
private theorem n5279_0_0j4 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5279_valid endpointValue5280_valid endpointPass5279_4
private theorem n5279_0_0j10 : SpanFeatureComponent (atomOwner ⟨5279,by decide⟩) 128 (⟨56918989,88473600,by decide,by decide⟩ : ℚ) (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5279_valid endpointValue5280_valid endpointPass5279_10
theorem atomReplay5279 : Numerics.SpanFeatureBounds (atomOwner ⟨5279,by decide⟩) (atomSpan ⟨5279,by decide⟩) (atomLeft ⟨5279,by decide⟩) (atomRight ⟨5279,by decide⟩) := by
  have hs : atomSpan ⟨5279,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5279,by decide⟩ = (⟨56918989,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5279,by decide⟩ = (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5279_0_0j0
  · exact n5279_0_0j1
  · exact n5279_0_0j2
  · exact n5279_0_0j3
  · exact n5279_0_0j4
  · exact n5279_0_0j5
  · exact n5279_0_0j6
  · exact n5279_0_0j7
  · exact n5279_0_0j8
  · exact n5279_0_0j9
  · exact n5279_0_0j10

theorem replayPart164 : CoversIndices AtomReplayed 5248 5280 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5248 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5248
  · intro h
    exact atomReplay5249
  · intro h
    exact atomReplay5250
  · intro h
    exact atomReplay5251
  · intro h
    exact atomReplay5252
  · intro h
    exact atomReplay5253
  · intro h
    exact atomReplay5254
  · intro h
    exact atomReplay5255
  · intro h
    exact atomReplay5256
  · intro h
    exact atomReplay5257
  · intro h
    exact atomReplay5258
  · intro h
    exact atomReplay5259
  · intro h
    exact atomReplay5260
  · intro h
    exact atomReplay5261
  · intro h
    exact atomReplay5262
  · intro h
    exact atomReplay5263
  · intro h
    exact atomReplay5264
  · intro h
    exact atomReplay5265
  · intro h
    exact atomReplay5266
  · intro h
    exact atomReplay5267
  · intro h
    exact atomReplay5268
  · intro h
    exact atomReplay5269
  · intro h
    exact atomReplay5270
  · intro h
    exact atomReplay5271
  · intro h
    exact atomReplay5272
  · intro h
    exact atomReplay5273
  · intro h
    exact atomReplay5274
  · intro h
    exact atomReplay5275
  · intro h
    exact atomReplay5276
  · intro h
    exact atomReplay5277
  · intro h
    exact atomReplay5278
  · intro h
    exact atomReplay5279
end Frankl.CertificateFeature
