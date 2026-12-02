import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part169
import Frankl.CertificateFeatureReplay.Part167
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5408_0_0j0 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t0
private theorem n5408_0_0j1 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t1
private theorem n5408_0_0j2 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t2
private theorem n5408_0_0j3 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t3
private theorem n5408_0_0j5 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t5
private theorem n5408_0_0j6 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5408_0_0v (fun _ => activeSpan128) n5408_0_0t6
private theorem n5408_0_0j7 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t7
private theorem n5408_0_0j8 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t8
private theorem n5408_0_0j9 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5408_0_0v (by simp) n5408_0_0t9
private theorem n5408_0_0j4 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5408_valid endpointValue5409_valid endpointPass5408_4
private theorem n5408_0_0j10 : SpanFeatureComponent (atomOwner ⟨5408,by decide⟩) 128 (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5408_valid endpointValue5409_valid endpointPass5408_10
theorem atomReplay5408 : Numerics.SpanFeatureBounds (atomOwner ⟨5408,by decide⟩) (atomSpan ⟨5408,by decide⟩) (atomLeft ⟨5408,by decide⟩) (atomRight ⟨5408,by decide⟩) := by
  have hs : atomSpan ⟨5408,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5408,by decide⟩ = (⟨29190050999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5408,by decide⟩ = (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5408_0_0j0
  · exact n5408_0_0j1
  · exact n5408_0_0j2
  · exact n5408_0_0j3
  · exact n5408_0_0j4
  · exact n5408_0_0j5
  · exact n5408_0_0j6
  · exact n5408_0_0j7
  · exact n5408_0_0j8
  · exact n5408_0_0j9
  · exact n5408_0_0j10
private theorem n5409_0_0j0 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t0
private theorem n5409_0_0j1 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t1
private theorem n5409_0_0j2 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t2
private theorem n5409_0_0j3 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t3
private theorem n5409_0_0j5 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t5
private theorem n5409_0_0j6 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5409_0_0v (fun _ => activeSpan128) n5409_0_0t6
private theorem n5409_0_0j7 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t7
private theorem n5409_0_0j8 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t8
private theorem n5409_0_0j9 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5409_0_0v (by simp) n5409_0_0t9
private theorem n5409_0_0j4 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5409_valid endpointValue5410_valid endpointPass5409_4
private theorem n5409_0_0j10 : SpanFeatureComponent (atomOwner ⟨5409,by decide⟩) 128 (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5409_valid endpointValue5410_valid endpointPass5409_10
theorem atomReplay5409 : Numerics.SpanFeatureBounds (atomOwner ⟨5409,by decide⟩) (atomSpan ⟨5409,by decide⟩) (atomLeft ⟨5409,by decide⟩) (atomRight ⟨5409,by decide⟩) := by
  have hs : atomSpan ⟨5409,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5409,by decide⟩ = (⟨3648793931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5409,by decide⟩ = (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5409_0_0j0
  · exact n5409_0_0j1
  · exact n5409_0_0j2
  · exact n5409_0_0j3
  · exact n5409_0_0j4
  · exact n5409_0_0j5
  · exact n5409_0_0j6
  · exact n5409_0_0j7
  · exact n5409_0_0j8
  · exact n5409_0_0j9
  · exact n5409_0_0j10
private theorem n5410_0_0j0 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t0
private theorem n5410_0_0j1 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t1
private theorem n5410_0_0j2 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t2
private theorem n5410_0_0j3 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t3
private theorem n5410_0_0j5 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t5
private theorem n5410_0_0j6 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5410_0_0v (fun _ => activeSpan128) n5410_0_0t6
private theorem n5410_0_0j7 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t7
private theorem n5410_0_0j8 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t8
private theorem n5410_0_0j9 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5410_0_0v (by simp) n5410_0_0t9
private theorem n5410_0_0j4 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5410_valid endpointValue5411_valid endpointPass5410_4
private theorem n5410_0_0j10 : SpanFeatureComponent (atomOwner ⟨5410,by decide⟩) 128 (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) (⟨456108569,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5410_valid endpointValue5411_valid endpointPass5410_10
theorem atomReplay5410 : Numerics.SpanFeatureBounds (atomOwner ⟨5410,by decide⟩) (atomSpan ⟨5410,by decide⟩) (atomLeft ⟨5410,by decide⟩) (atomRight ⟨5410,by decide⟩) := by
  have hs : atomSpan ⟨5410,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5410,by decide⟩ = (⟨1081135207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5410,by decide⟩ = (⟨456108569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5410_0_0j0
  · exact n5410_0_0j1
  · exact n5410_0_0j2
  · exact n5410_0_0j3
  · exact n5410_0_0j4
  · exact n5410_0_0j5
  · exact n5410_0_0j6
  · exact n5410_0_0j7
  · exact n5410_0_0j8
  · exact n5410_0_0j9
  · exact n5410_0_0j10
private theorem n5411_0_0j0 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t0
private theorem n5411_0_0j1 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t1
private theorem n5411_0_0j2 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t2
private theorem n5411_0_0j3 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t3
private theorem n5411_0_0j5 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t5
private theorem n5411_0_0j6 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5411_0_0v (fun _ => activeSpan128) n5411_0_0t6
private theorem n5411_0_0j7 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t7
private theorem n5411_0_0j8 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t8
private theorem n5411_0_0j9 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5411_0_0v (by simp) n5411_0_0t9
private theorem n5411_0_0j4 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5411_valid endpointValue5412_valid endpointPass5411_4
private theorem n5411_0_0j10 : SpanFeatureComponent (atomOwner ⟨5411,by decide⟩) 128 (⟨456108569,707788800,by decide,by decide⟩ : ℚ) (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5411_valid endpointValue5412_valid endpointPass5411_10
theorem atomReplay5411 : Numerics.SpanFeatureBounds (atomOwner ⟨5411,by decide⟩) (atomSpan ⟨5411,by decide⟩) (atomLeft ⟨5411,by decide⟩) (atomRight ⟨5411,by decide⟩) := by
  have hs : atomSpan ⟨5411,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5411,by decide⟩ = (⟨456108569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5411,by decide⟩ = (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5411_0_0j0
  · exact n5411_0_0j1
  · exact n5411_0_0j2
  · exact n5411_0_0j3
  · exact n5411_0_0j4
  · exact n5411_0_0j5
  · exact n5411_0_0j6
  · exact n5411_0_0j7
  · exact n5411_0_0j8
  · exact n5411_0_0j9
  · exact n5411_0_0j10
private theorem n5412_0_0j0 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t0
private theorem n5412_0_0j1 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t1
private theorem n5412_0_0j2 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t2
private theorem n5412_0_0j3 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t3
private theorem n5412_0_0j5 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t5
private theorem n5412_0_0j6 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5412_0_0v (fun _ => activeSpan128) n5412_0_0t6
private theorem n5412_0_0j7 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t7
private theorem n5412_0_0j8 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t8
private theorem n5412_0_0j9 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5412_0_0v (by simp) n5412_0_0t9
private theorem n5412_0_0j4 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5412_valid endpointValue5413_valid endpointPass5412_4
private theorem n5412_0_0j10 : SpanFeatureComponent (atomOwner ⟨5412,by decide⟩) 128 (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) (⟨135146019,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5412_valid endpointValue5413_valid endpointPass5412_10
theorem atomReplay5412 : Numerics.SpanFeatureBounds (atomOwner ⟨5412,by decide⟩) (atomSpan ⟨5412,by decide⟩) (atomLeft ⟨5412,by decide⟩) (atomRight ⟨5412,by decide⟩) := by
  have hs : atomSpan ⟨5412,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5412,by decide⟩ = (⟨29191244923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5412,by decide⟩ = (⟨135146019,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5412_0_0j0
  · exact n5412_0_0j1
  · exact n5412_0_0j2
  · exact n5412_0_0j3
  · exact n5412_0_0j4
  · exact n5412_0_0j5
  · exact n5412_0_0j6
  · exact n5412_0_0j7
  · exact n5412_0_0j8
  · exact n5412_0_0j9
  · exact n5412_0_0j10
private theorem n5413_0_0j0 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t0
private theorem n5413_0_0j1 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t1
private theorem n5413_0_0j2 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t2
private theorem n5413_0_0j3 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t3
private theorem n5413_0_0j5 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t5
private theorem n5413_0_0j6 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5413_0_0v (fun _ => activeSpan128) n5413_0_0t6
private theorem n5413_0_0j7 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t7
private theorem n5413_0_0j8 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t8
private theorem n5413_0_0j9 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5413_0_0v (by simp) n5413_0_0t9
private theorem n5413_0_0j4 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5413_valid endpointValue5414_valid endpointPass5413_4
private theorem n5413_0_0j10 : SpanFeatureComponent (atomOwner ⟨5413,by decide⟩) 128 (⟨135146019,209715200,by decide,by decide⟩ : ℚ) (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5413_valid endpointValue5414_valid endpointPass5413_10
theorem atomReplay5413 : Numerics.SpanFeatureBounds (atomOwner ⟨5413,by decide⟩) (atomSpan ⟨5413,by decide⟩) (atomLeft ⟨5413,by decide⟩) (atomRight ⟨5413,by decide⟩) := by
  have hs : atomSpan ⟨5413,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5413,by decide⟩ = (⟨135146019,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5413,by decide⟩ = (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5413_0_0j0
  · exact n5413_0_0j1
  · exact n5413_0_0j2
  · exact n5413_0_0j3
  · exact n5413_0_0j4
  · exact n5413_0_0j5
  · exact n5413_0_0j6
  · exact n5413_0_0j7
  · exact n5413_0_0j8
  · exact n5413_0_0j9
  · exact n5413_0_0j10
private theorem n5414_0_0j0 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t0
private theorem n5414_0_0j1 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t1
private theorem n5414_0_0j2 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t2
private theorem n5414_0_0j3 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t3
private theorem n5414_0_0j5 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t5
private theorem n5414_0_0j6 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5414_0_0v (fun _ => activeSpan128) n5414_0_0t6
private theorem n5414_0_0j7 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t7
private theorem n5414_0_0j8 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t8
private theorem n5414_0_0j9 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5414_0_0v (by simp) n5414_0_0t9
private theorem n5414_0_0j4 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5414_valid endpointValue5415_valid endpointPass5414_4
private theorem n5414_0_0j10 : SpanFeatureComponent (atomOwner ⟨5414,by decide⟩) 128 (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) (⟨890873,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5414_valid endpointValue5415_valid endpointPass5414_10
theorem atomReplay5414 : Numerics.SpanFeatureBounds (atomOwner ⟨5414,by decide⟩) (atomSpan ⟨5414,by decide⟩) (atomLeft ⟨5414,by decide⟩) (atomRight ⟨5414,by decide⟩) := by
  have hs : atomSpan ⟨5414,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5414,by decide⟩ = (⟨29191833953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5414,by decide⟩ = (⟨890873,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5414_0_0j0
  · exact n5414_0_0j1
  · exact n5414_0_0j2
  · exact n5414_0_0j3
  · exact n5414_0_0j4
  · exact n5414_0_0j5
  · exact n5414_0_0j6
  · exact n5414_0_0j7
  · exact n5414_0_0j8
  · exact n5414_0_0j9
  · exact n5414_0_0j10
private theorem n5415_0_0j0 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t0
private theorem n5415_0_0j1 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t1
private theorem n5415_0_0j2 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t2
private theorem n5415_0_0j3 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t3
private theorem n5415_0_0j5 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t5
private theorem n5415_0_0j6 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5415_0_0v (fun _ => activeSpan128) n5415_0_0t6
private theorem n5415_0_0j7 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t7
private theorem n5415_0_0j8 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t8
private theorem n5415_0_0j9 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5415_0_0v (by simp) n5415_0_0t9
private theorem n5415_0_0j4 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5415_valid endpointValue5416_valid endpointPass5415_4
private theorem n5415_0_0j10 : SpanFeatureComponent (atomOwner ⟨5415,by decide⟩) 128 (⟨890873,1382400,by decide,by decide⟩ : ℚ) (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5415_valid endpointValue5416_valid endpointPass5415_10
theorem atomReplay5415 : Numerics.SpanFeatureBounds (atomOwner ⟨5415,by decide⟩) (atomSpan ⟨5415,by decide⟩) (atomLeft ⟨5415,by decide⟩) (atomRight ⟨5415,by decide⟩) := by
  have hs : atomSpan ⟨5415,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5415,by decide⟩ = (⟨890873,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5415,by decide⟩ = (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5415_0_0j0
  · exact n5415_0_0j1
  · exact n5415_0_0j2
  · exact n5415_0_0j3
  · exact n5415_0_0j4
  · exact n5415_0_0j5
  · exact n5415_0_0j6
  · exact n5415_0_0j7
  · exact n5415_0_0j8
  · exact n5415_0_0j9
  · exact n5415_0_0j10
private theorem n5416_0_0j0 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t0
private theorem n5416_0_0j1 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t1
private theorem n5416_0_0j2 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t2
private theorem n5416_0_0j3 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t3
private theorem n5416_0_0j5 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t5
private theorem n5416_0_0j6 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5416_0_0v (fun _ => activeSpan128) n5416_0_0t6
private theorem n5416_0_0j7 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t7
private theorem n5416_0_0j8 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t8
private theorem n5416_0_0j9 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5416_0_0v (by simp) n5416_0_0t9
private theorem n5416_0_0j4 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5416_valid endpointValue5417_valid endpointPass5416_4
private theorem n5416_0_0j10 : SpanFeatureComponent (atomOwner ⟨5416,by decide⟩) 128 (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5416_valid endpointValue5417_valid endpointPass5416_10
theorem atomReplay5416 : Numerics.SpanFeatureBounds (atomOwner ⟨5416,by decide⟩) (atomSpan ⟨5416,by decide⟩) (atomLeft ⟨5416,by decide⟩) (atomRight ⟨5416,by decide⟩) := by
  have hs : atomSpan ⟨5416,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5416,by decide⟩ = (⟨1081200653,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5416,by decide⟩ = (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5416_0_0j0
  · exact n5416_0_0j1
  · exact n5416_0_0j2
  · exact n5416_0_0j3
  · exact n5416_0_0j4
  · exact n5416_0_0j5
  · exact n5416_0_0j6
  · exact n5416_0_0j7
  · exact n5416_0_0j8
  · exact n5416_0_0j9
  · exact n5416_0_0j10
private theorem n5417_0_0j0 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t0
private theorem n5417_0_0j1 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t1
private theorem n5417_0_0j2 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t2
private theorem n5417_0_0j3 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t3
private theorem n5417_0_0j5 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t5
private theorem n5417_0_0j6 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5417_0_0v (fun _ => activeSpan128) n5417_0_0t6
private theorem n5417_0_0j7 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t7
private theorem n5417_0_0j8 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t8
private theorem n5417_0_0j9 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5417_0_0v (by simp) n5417_0_0t9
private theorem n5417_0_0j4 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5417_valid endpointValue5418_valid endpointPass5417_4
private theorem n5417_0_0j10 : SpanFeatureComponent (atomOwner ⟨5417,by decide⟩) 128 (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5417_valid endpointValue5418_valid endpointPass5417_10
theorem atomReplay5417 : Numerics.SpanFeatureBounds (atomOwner ⟨5417,by decide⟩) (atomSpan ⟨5417,by decide⟩) (atomLeft ⟨5417,by decide⟩) (atomRight ⟨5417,by decide⟩) := by
  have hs : atomSpan ⟨5417,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5417,by decide⟩ = (⟨3649088431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5417,by decide⟩ = (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5417_0_0j0
  · exact n5417_0_0j1
  · exact n5417_0_0j2
  · exact n5417_0_0j3
  · exact n5417_0_0j4
  · exact n5417_0_0j5
  · exact n5417_0_0j6
  · exact n5417_0_0j7
  · exact n5417_0_0j8
  · exact n5417_0_0j9
  · exact n5417_0_0j10
private theorem n5418_0_0j0 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t0
private theorem n5418_0_0j1 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t1
private theorem n5418_0_0j2 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t2
private theorem n5418_0_0j3 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t3
private theorem n5418_0_0j5 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t5
private theorem n5418_0_0j6 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5418_0_0v (fun _ => activeSpan128) n5418_0_0t6
private theorem n5418_0_0j7 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t7
private theorem n5418_0_0j8 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t8
private theorem n5418_0_0j9 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5418_0_0v (by simp) n5418_0_0t9
private theorem n5418_0_0j4 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5418_valid endpointValue5419_valid endpointPass5418_4
private theorem n5418_0_0j10 : SpanFeatureComponent (atomOwner ⟨5418,by decide⟩) 128 (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) (⟨16894261,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5418_valid endpointValue5419_valid endpointPass5418_10
theorem atomReplay5418 : Numerics.SpanFeatureBounds (atomOwner ⟨5418,by decide⟩) (atomSpan ⟨5418,by decide⟩) (atomLeft ⟨5418,by decide⟩) (atomRight ⟨5418,by decide⟩) := by
  have hs : atomSpan ⟨5418,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5418,by decide⟩ = (⟨29192995909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5418,by decide⟩ = (⟨16894261,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5418_0_0j0
  · exact n5418_0_0j1
  · exact n5418_0_0j2
  · exact n5418_0_0j3
  · exact n5418_0_0j4
  · exact n5418_0_0j5
  · exact n5418_0_0j6
  · exact n5418_0_0j7
  · exact n5418_0_0j8
  · exact n5418_0_0j9
  · exact n5418_0_0j10
private theorem n5419_0_0j0 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t0
private theorem n5419_0_0j1 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t1
private theorem n5419_0_0j2 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t2
private theorem n5419_0_0j3 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t3
private theorem n5419_0_0j5 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t5
private theorem n5419_0_0j6 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5419_0_0v (fun _ => activeSpan128) n5419_0_0t6
private theorem n5419_0_0j7 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t7
private theorem n5419_0_0j8 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t8
private theorem n5419_0_0j9 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5419_0_0v (by simp) n5419_0_0t9
private theorem n5419_0_0j4 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5419_valid endpointValue5420_valid endpointPass5419_4
private theorem n5419_0_0j10 : SpanFeatureComponent (atomOwner ⟨5419,by decide⟩) 128 (⟨16894261,26214400,by decide,by decide⟩ : ℚ) (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5419_valid endpointValue5420_valid endpointPass5419_10
theorem atomReplay5419 : Numerics.SpanFeatureBounds (atomOwner ⟨5419,by decide⟩) (atomSpan ⟨5419,by decide⟩) (atomLeft ⟨5419,by decide⟩) (atomRight ⟨5419,by decide⟩) := by
  have hs : atomSpan ⟨5419,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5419,by decide⟩ = (⟨16894261,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5419,by decide⟩ = (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5419_0_0j0
  · exact n5419_0_0j1
  · exact n5419_0_0j2
  · exact n5419_0_0j3
  · exact n5419_0_0j4
  · exact n5419_0_0j5
  · exact n5419_0_0j6
  · exact n5419_0_0j7
  · exact n5419_0_0j8
  · exact n5419_0_0j9
  · exact n5419_0_0j10
private theorem n5420_0_0j0 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t0
private theorem n5420_0_0j1 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t1
private theorem n5420_0_0j2 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t2
private theorem n5420_0_0j3 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t3
private theorem n5420_0_0j5 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t5
private theorem n5420_0_0j6 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5420_0_0v (fun _ => activeSpan128) n5420_0_0t6
private theorem n5420_0_0j7 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t7
private theorem n5420_0_0j8 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t8
private theorem n5420_0_0j9 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5420_0_0v (by simp) n5420_0_0t9
private theorem n5420_0_0j4 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5420_valid endpointValue5421_valid endpointPass5420_4
private theorem n5420_0_0j10 : SpanFeatureComponent (atomOwner ⟨5420,by decide⟩) 128 (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5420_valid endpointValue5421_valid endpointPass5420_10
theorem atomReplay5420 : Numerics.SpanFeatureBounds (atomOwner ⟨5420,by decide⟩) (atomSpan ⟨5420,by decide⟩) (atomLeft ⟨5420,by decide⟩) (atomRight ⟨5420,by decide⟩) := by
  have hs : atomSpan ⟨5420,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5420,by decide⟩ = (⟨29193568739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5420,by decide⟩ = (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5420_0_0j0
  · exact n5420_0_0j1
  · exact n5420_0_0j2
  · exact n5420_0_0j3
  · exact n5420_0_0j4
  · exact n5420_0_0j5
  · exact n5420_0_0j6
  · exact n5420_0_0j7
  · exact n5420_0_0j8
  · exact n5420_0_0j9
  · exact n5420_0_0j10
private theorem n5421_0_0j0 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t0
private theorem n5421_0_0j1 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t1
private theorem n5421_0_0j2 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t2
private theorem n5421_0_0j3 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t3
private theorem n5421_0_0j5 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t5
private theorem n5421_0_0j6 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5421_0_0v (fun _ => activeSpan128) n5421_0_0t6
private theorem n5421_0_0j7 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t7
private theorem n5421_0_0j8 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t8
private theorem n5421_0_0j9 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5421_0_0v (by simp) n5421_0_0t9
private theorem n5421_0_0j4 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5421_valid endpointValue5422_valid endpointPass5421_4
private theorem n5421_0_0j10 : SpanFeatureComponent (atomOwner ⟨5421,by decide⟩) 128 (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5421_valid endpointValue5422_valid endpointPass5421_10
theorem atomReplay5421 : Numerics.SpanFeatureBounds (atomOwner ⟨5421,by decide⟩) (atomSpan ⟨5421,by decide⟩) (atomLeft ⟨5421,by decide⟩) (atomRight ⟨5421,by decide⟩) := by
  have hs : atomSpan ⟨5421,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5421,by decide⟩ = (⟨3649231637,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5421,by decide⟩ = (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5421_0_0j0
  · exact n5421_0_0j1
  · exact n5421_0_0j2
  · exact n5421_0_0j3
  · exact n5421_0_0j4
  · exact n5421_0_0j5
  · exact n5421_0_0j6
  · exact n5421_0_0j7
  · exact n5421_0_0j8
  · exact n5421_0_0j9
  · exact n5421_0_0j10
private theorem n5422_0_0j0 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t0
private theorem n5422_0_0j1 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t1
private theorem n5422_0_0j2 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t2
private theorem n5422_0_0j3 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t3
private theorem n5422_0_0j5 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t5
private theorem n5422_0_0j6 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5422_0_0v (fun _ => activeSpan128) n5422_0_0t6
private theorem n5422_0_0j7 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t7
private theorem n5422_0_0j8 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t8
private theorem n5422_0_0j9 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5422_0_0v (by simp) n5422_0_0t9
private theorem n5422_0_0j4 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5422_valid endpointValue5423_valid endpointPass5422_4
private theorem n5422_0_0j10 : SpanFeatureComponent (atomOwner ⟨5422,by decide⟩) 128 (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) (⟨57020347,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5422_valid endpointValue5423_valid endpointPass5422_10
theorem atomReplay5422 : Numerics.SpanFeatureBounds (atomOwner ⟨5422,by decide⟩) (atomSpan ⟨5422,by decide⟩) (atomLeft ⟨5422,by decide⟩) (atomRight ⟨5422,by decide⟩) := by
  have hs : atomSpan ⟨5422,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5422,by decide⟩ = (⟨1081264299,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5422,by decide⟩ = (⟨57020347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5422_0_0j0
  · exact n5422_0_0j1
  · exact n5422_0_0j2
  · exact n5422_0_0j3
  · exact n5422_0_0j4
  · exact n5422_0_0j5
  · exact n5422_0_0j6
  · exact n5422_0_0j7
  · exact n5422_0_0j8
  · exact n5422_0_0j9
  · exact n5422_0_0j10
private theorem n5423_0_0j0 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t0
private theorem n5423_0_0j1 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t1
private theorem n5423_0_0j2 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t2
private theorem n5423_0_0j3 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t3
private theorem n5423_0_0j5 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t5
private theorem n5423_0_0j6 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5423_0_0v (fun _ => activeSpan128) n5423_0_0t6
private theorem n5423_0_0j7 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t7
private theorem n5423_0_0j8 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t8
private theorem n5423_0_0j9 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5423_0_0v (by simp) n5423_0_0t9
private theorem n5423_0_0j4 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5423_valid endpointValue5424_valid endpointPass5423_4
private theorem n5423_0_0j10 : SpanFeatureComponent (atomOwner ⟨5423,by decide⟩) 128 (⟨57020347,88473600,by decide,by decide⟩ : ℚ) (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5423_valid endpointValue5424_valid endpointPass5423_10
theorem atomReplay5423 : Numerics.SpanFeatureBounds (atomOwner ⟨5423,by decide⟩) (atomSpan ⟨5423,by decide⟩) (atomLeft ⟨5423,by decide⟩) (atomRight ⟨5423,by decide⟩) := by
  have hs : atomSpan ⟨5423,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5423,by decide⟩ = (⟨57020347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5423,by decide⟩ = (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5423_0_0j0
  · exact n5423_0_0j1
  · exact n5423_0_0j2
  · exact n5423_0_0j3
  · exact n5423_0_0j4
  · exact n5423_0_0j5
  · exact n5423_0_0j6
  · exact n5423_0_0j7
  · exact n5423_0_0j8
  · exact n5423_0_0j9
  · exact n5423_0_0j10
private theorem n5424_0_0j0 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t0
private theorem n5424_0_0j1 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t1
private theorem n5424_0_0j2 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t2
private theorem n5424_0_0j3 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t3
private theorem n5424_0_0j5 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t5
private theorem n5424_0_0j6 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5424_0_0v (fun _ => activeSpan128) n5424_0_0t6
private theorem n5424_0_0j7 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t7
private theorem n5424_0_0j8 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t8
private theorem n5424_0_0j9 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5424_0_0v (by simp) n5424_0_0t9
private theorem n5424_0_0j4 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5424_valid endpointValue5425_valid endpointPass5424_4
private theorem n5424_0_0j10 : SpanFeatureComponent (atomOwner ⟨5424,by decide⟩) 128 (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) (⟨135161929,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5424_valid endpointValue5425_valid endpointPass5424_10
theorem atomReplay5424 : Numerics.SpanFeatureBounds (atomOwner ⟨5424,by decide⟩) (atomSpan ⟨5424,by decide⟩) (atomLeft ⟨5424,by decide⟩) (atomRight ⟨5424,by decide⟩) := by
  have hs : atomSpan ⟨5424,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5424,by decide⟩ = (⟨29194697863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5424,by decide⟩ = (⟨135161929,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5424_0_0j0
  · exact n5424_0_0j1
  · exact n5424_0_0j2
  · exact n5424_0_0j3
  · exact n5424_0_0j4
  · exact n5424_0_0j5
  · exact n5424_0_0j6
  · exact n5424_0_0j7
  · exact n5424_0_0j8
  · exact n5424_0_0j9
  · exact n5424_0_0j10
private theorem n5425_0_0j0 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t0
private theorem n5425_0_0j1 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t1
private theorem n5425_0_0j2 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t2
private theorem n5425_0_0j3 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t3
private theorem n5425_0_0j5 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t5
private theorem n5425_0_0j6 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5425_0_0v (fun _ => activeSpan128) n5425_0_0t6
private theorem n5425_0_0j7 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t7
private theorem n5425_0_0j8 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t8
private theorem n5425_0_0j9 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5425_0_0v (by simp) n5425_0_0t9
private theorem n5425_0_0j4 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5425_valid endpointValue5426_valid endpointPass5425_4
private theorem n5425_0_0j10 : SpanFeatureComponent (atomOwner ⟨5425,by decide⟩) 128 (⟨135161929,209715200,by decide,by decide⟩ : ℚ) (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5425_valid endpointValue5426_valid endpointPass5425_10
theorem atomReplay5425 : Numerics.SpanFeatureBounds (atomOwner ⟨5425,by decide⟩) (atomSpan ⟨5425,by decide⟩) (atomLeft ⟨5425,by decide⟩) (atomRight ⟨5425,by decide⟩) := by
  have hs : atomSpan ⟨5425,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5425,by decide⟩ = (⟨135161929,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5425,by decide⟩ = (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5425_0_0j0
  · exact n5425_0_0j1
  · exact n5425_0_0j2
  · exact n5425_0_0j3
  · exact n5425_0_0j4
  · exact n5425_0_0j5
  · exact n5425_0_0j6
  · exact n5425_0_0j7
  · exact n5425_0_0j8
  · exact n5425_0_0j9
  · exact n5425_0_0j10
private theorem n5426_0_0j0 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t0
private theorem n5426_0_0j1 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t1
private theorem n5426_0_0j2 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t2
private theorem n5426_0_0j3 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t3
private theorem n5426_0_0j5 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t5
private theorem n5426_0_0j6 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5426_0_0v (fun _ => activeSpan128) n5426_0_0t6
private theorem n5426_0_0j7 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t7
private theorem n5426_0_0j8 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t8
private theorem n5426_0_0j9 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5426_0_0v (by simp) n5426_0_0t9
private theorem n5426_0_0j4 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5426_valid endpointValue5427_valid endpointPass5426_4
private theorem n5426_0_0j10 : SpanFeatureComponent (atomOwner ⟨5426,by decide⟩) 128 (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) (⟨456180157,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5426_valid endpointValue5427_valid endpointPass5426_10
theorem atomReplay5426 : Numerics.SpanFeatureBounds (atomOwner ⟨5426,by decide⟩) (atomSpan ⟨5426,by decide⟩) (atomLeft ⟨5426,by decide⟩) (atomRight ⟨5426,by decide⟩) := by
  have hs : atomSpan ⟨5426,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5426,by decide⟩ = (⟨29195254061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5426,by decide⟩ = (⟨456180157,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5426_0_0j0
  · exact n5426_0_0j1
  · exact n5426_0_0j2
  · exact n5426_0_0j3
  · exact n5426_0_0j4
  · exact n5426_0_0j5
  · exact n5426_0_0j6
  · exact n5426_0_0j7
  · exact n5426_0_0j8
  · exact n5426_0_0j9
  · exact n5426_0_0j10
private theorem n5427_0_0j0 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t0
private theorem n5427_0_0j1 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t1
private theorem n5427_0_0j2 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t2
private theorem n5427_0_0j3 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t3
private theorem n5427_0_0j5 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t5
private theorem n5427_0_0j6 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5427_0_0v (fun _ => activeSpan128) n5427_0_0t6
private theorem n5427_0_0j7 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t7
private theorem n5427_0_0j8 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t8
private theorem n5427_0_0j9 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5427_0_0v (by simp) n5427_0_0t9
private theorem n5427_0_0j4 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5427_valid endpointValue5428_valid endpointPass5427_4
private theorem n5427_0_0j10 : SpanFeatureComponent (atomOwner ⟨5427,by decide⟩) 128 (⟨456180157,707788800,by decide,by decide⟩ : ℚ) (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5427_valid endpointValue5428_valid endpointPass5427_10
theorem atomReplay5427 : Numerics.SpanFeatureBounds (atomOwner ⟨5427,by decide⟩) (atomSpan ⟨5427,by decide⟩) (atomLeft ⟨5427,by decide⟩) (atomRight ⟨5427,by decide⟩) := by
  have hs : atomSpan ⟨5427,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5427,by decide⟩ = (⟨456180157,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5427,by decide⟩ = (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5427_0_0j0
  · exact n5427_0_0j1
  · exact n5427_0_0j2
  · exact n5427_0_0j3
  · exact n5427_0_0j4
  · exact n5427_0_0j5
  · exact n5427_0_0j6
  · exact n5427_0_0j7
  · exact n5427_0_0j8
  · exact n5427_0_0j9
  · exact n5427_0_0j10
private theorem n5428_0_0j0 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t0
private theorem n5428_0_0j1 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t1
private theorem n5428_0_0j2 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t2
private theorem n5428_0_0j3 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t3
private theorem n5428_0_0j5 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t5
private theorem n5428_0_0j6 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5428_0_0v (fun _ => activeSpan128) n5428_0_0t6
private theorem n5428_0_0j7 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t7
private theorem n5428_0_0j8 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t8
private theorem n5428_0_0j9 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5428_0_0v (by simp) n5428_0_0t9
private theorem n5428_0_0j4 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5428_valid endpointValue5429_valid endpointPass5428_4
private theorem n5428_0_0j10 : SpanFeatureComponent (atomOwner ⟨5428,by decide⟩) 128 (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5428_valid endpointValue5429_valid endpointPass5428_10
theorem atomReplay5428 : Numerics.SpanFeatureBounds (atomOwner ⟨5428,by decide⟩) (atomSpan ⟨5428,by decide⟩) (atomLeft ⟨5428,by decide⟩) (atomRight ⟨5428,by decide⟩) := by
  have hs : atomSpan ⟨5428,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5428,by decide⟩ = (⟨1081326097,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5428,by decide⟩ = (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5428_0_0j0
  · exact n5428_0_0j1
  · exact n5428_0_0j2
  · exact n5428_0_0j3
  · exact n5428_0_0j4
  · exact n5428_0_0j5
  · exact n5428_0_0j6
  · exact n5428_0_0j7
  · exact n5428_0_0j8
  · exact n5428_0_0j9
  · exact n5428_0_0j10
private theorem n5429_0_0j0 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t0
private theorem n5429_0_0j1 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t1
private theorem n5429_0_0j2 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t2
private theorem n5429_0_0j3 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t3
private theorem n5429_0_0j5 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t5
private theorem n5429_0_0j6 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5429_0_0v (fun _ => activeSpan128) n5429_0_0t6
private theorem n5429_0_0j7 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t7
private theorem n5429_0_0j8 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t8
private theorem n5429_0_0j9 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5429_0_0v (by simp) n5429_0_0t9
private theorem n5429_0_0j4 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5429_valid endpointValue5430_valid endpointPass5429_4
private theorem n5429_0_0j10 : SpanFeatureComponent (atomOwner ⟨5429,by decide⟩) 128 (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5429_valid endpointValue5430_valid endpointPass5429_10
theorem atomReplay5429 : Numerics.SpanFeatureBounds (atomOwner ⟨5429,by decide⟩) (atomSpan ⟨5429,by decide⟩) (atomLeft ⟨5429,by decide⟩) (atomRight ⟨5429,by decide⟩) := by
  have hs : atomSpan ⟨5429,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5429,by decide⟩ = (⟨3649509721,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5429,by decide⟩ = (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5429_0_0j0
  · exact n5429_0_0j1
  · exact n5429_0_0j2
  · exact n5429_0_0j3
  · exact n5429_0_0j4
  · exact n5429_0_0j5
  · exact n5429_0_0j6
  · exact n5429_0_0j7
  · exact n5429_0_0j8
  · exact n5429_0_0j9
  · exact n5429_0_0j10
private theorem n5430_0_0j0 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t0
private theorem n5430_0_0j1 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t1
private theorem n5430_0_0j2 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t2
private theorem n5430_0_0j3 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t3
private theorem n5430_0_0j5 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t5
private theorem n5430_0_0j6 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5430_0_0v (fun _ => activeSpan128) n5430_0_0t6
private theorem n5430_0_0j7 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t7
private theorem n5430_0_0j8 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t8
private theorem n5430_0_0j9 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5430_0_0v (by simp) n5430_0_0t9
private theorem n5430_0_0j4 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5430_valid endpointValue5431_valid endpointPass5430_4
private theorem n5430_0_0j10 : SpanFeatureComponent (atomOwner ⟨5430,by decide⟩) 128 (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) (⟨264003,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5430_valid endpointValue5431_valid endpointPass5430_10
theorem atomReplay5430 : Numerics.SpanFeatureBounds (atomOwner ⟨5430,by decide⟩) (atomSpan ⟨5430,by decide⟩) (atomLeft ⟨5430,by decide⟩) (atomRight ⟨5430,by decide⟩) := by
  have hs : atomSpan ⟨5430,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5430,by decide⟩ = (⟨29196349489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5430,by decide⟩ = (⟨264003,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5430_0_0j0
  · exact n5430_0_0j1
  · exact n5430_0_0j2
  · exact n5430_0_0j3
  · exact n5430_0_0j4
  · exact n5430_0_0j5
  · exact n5430_0_0j6
  · exact n5430_0_0j7
  · exact n5430_0_0j8
  · exact n5430_0_0j9
  · exact n5430_0_0j10
private theorem n5431_0_0j0 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t0
private theorem n5431_0_0j1 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t1
private theorem n5431_0_0j2 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t2
private theorem n5431_0_0j3 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t3
private theorem n5431_0_0j5 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t5
private theorem n5431_0_0j6 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5431_0_0v (fun _ => activeSpan128) n5431_0_0t6
private theorem n5431_0_0j7 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t7
private theorem n5431_0_0j8 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t8
private theorem n5431_0_0j9 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5431_0_0v (by simp) n5431_0_0t9
private theorem n5431_0_0j4 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5431_valid endpointValue5432_valid endpointPass5431_4
private theorem n5431_0_0j10 : SpanFeatureComponent (atomOwner ⟨5431,by decide⟩) 128 (⟨264003,409600,by decide,by decide⟩ : ℚ) (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5431_valid endpointValue5432_valid endpointPass5431_10
theorem atomReplay5431 : Numerics.SpanFeatureBounds (atomOwner ⟨5431,by decide⟩) (atomSpan ⟨5431,by decide⟩) (atomLeft ⟨5431,by decide⟩) (atomRight ⟨5431,by decide⟩) := by
  have hs : atomSpan ⟨5431,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5431,by decide⟩ = (⟨264003,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5431,by decide⟩ = (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5431_0_0j0
  · exact n5431_0_0j1
  · exact n5431_0_0j2
  · exact n5431_0_0j3
  · exact n5431_0_0j4
  · exact n5431_0_0j5
  · exact n5431_0_0j6
  · exact n5431_0_0j7
  · exact n5431_0_0j8
  · exact n5431_0_0j9
  · exact n5431_0_0j10
private theorem n5432_0_0j0 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t0
private theorem n5432_0_0j1 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t1
private theorem n5432_0_0j2 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t2
private theorem n5432_0_0j3 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t3
private theorem n5432_0_0j5 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t5
private theorem n5432_0_0j6 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5432_0_0v (fun _ => activeSpan128) n5432_0_0t6
private theorem n5432_0_0j7 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t7
private theorem n5432_0_0j8 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t8
private theorem n5432_0_0j9 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5432_0_0v (by simp) n5432_0_0t9
private theorem n5432_0_0j4 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5432_valid endpointValue5433_valid endpointPass5432_4
private theorem n5432_0_0j10 : SpanFeatureComponent (atomOwner ⟨5432,by decide⟩) 128 (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5432_valid endpointValue5433_valid endpointPass5432_10
theorem atomReplay5432 : Numerics.SpanFeatureBounds (atomOwner ⟨5432,by decide⟩) (atomSpan ⟨5432,by decide⟩) (atomLeft ⟨5432,by decide⟩) (atomRight ⟨5432,by decide⟩) := by
  have hs : atomSpan ⟨5432,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5432,by decide⟩ = (⟨29196888623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5432,by decide⟩ = (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5432_0_0j0
  · exact n5432_0_0j1
  · exact n5432_0_0j2
  · exact n5432_0_0j3
  · exact n5432_0_0j4
  · exact n5432_0_0j5
  · exact n5432_0_0j6
  · exact n5432_0_0j7
  · exact n5432_0_0j8
  · exact n5432_0_0j9
  · exact n5432_0_0j10
private theorem n5433_0_0j0 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t0
private theorem n5433_0_0j1 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t1
private theorem n5433_0_0j2 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t2
private theorem n5433_0_0j3 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t3
private theorem n5433_0_0j5 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t5
private theorem n5433_0_0j6 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5433_0_0v (fun _ => activeSpan128) n5433_0_0t6
private theorem n5433_0_0j7 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t7
private theorem n5433_0_0j8 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t8
private theorem n5433_0_0j9 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5433_0_0v (by simp) n5433_0_0t9
private theorem n5433_0_0j4 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5433_valid endpointValue5434_valid endpointPass5433_4
private theorem n5433_0_0j10 : SpanFeatureComponent (atomOwner ⟨5433,by decide⟩) 128 (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5433_valid endpointValue5434_valid endpointPass5433_10
theorem atomReplay5433 : Numerics.SpanFeatureBounds (atomOwner ⟨5433,by decide⟩) (atomSpan ⟨5433,by decide⟩) (atomLeft ⟨5433,by decide⟩) (atomRight ⟨5433,by decide⟩) := by
  have hs : atomSpan ⟨5433,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5433,by decide⟩ = (⟨3649644503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5433,by decide⟩ = (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5433_0_0j0
  · exact n5433_0_0j1
  · exact n5433_0_0j2
  · exact n5433_0_0j3
  · exact n5433_0_0j4
  · exact n5433_0_0j5
  · exact n5433_0_0j6
  · exact n5433_0_0j7
  · exact n5433_0_0j8
  · exact n5433_0_0j9
  · exact n5433_0_0j10
private theorem n5434_0_0j0 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t0
private theorem n5434_0_0j1 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t1
private theorem n5434_0_0j2 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t2
private theorem n5434_0_0j3 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t3
private theorem n5434_0_0j5 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t5
private theorem n5434_0_0j6 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5434_0_0v (fun _ => activeSpan128) n5434_0_0t6
private theorem n5434_0_0j7 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t7
private theorem n5434_0_0j8 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t8
private theorem n5434_0_0j9 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5434_0_0v (by simp) n5434_0_0t9
private theorem n5434_0_0j4 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5434_valid endpointValue5435_valid endpointPass5434_4
private theorem n5434_0_0j10 : SpanFeatureComponent (atomOwner ⟨5434,by decide⟩) 128 (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) (⟨456213851,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5434_valid endpointValue5435_valid endpointPass5434_10
theorem atomReplay5434 : Numerics.SpanFeatureBounds (atomOwner ⟨5434,by decide⟩) (atomSpan ⟨5434,by decide⟩) (atomLeft ⟨5434,by decide⟩) (atomRight ⟨5434,by decide⟩) := by
  have hs : atomSpan ⟨5434,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5434,by decide⟩ = (⟨1081385999,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5434,by decide⟩ = (⟨456213851,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5434_0_0j0
  · exact n5434_0_0j1
  · exact n5434_0_0j2
  · exact n5434_0_0j3
  · exact n5434_0_0j4
  · exact n5434_0_0j5
  · exact n5434_0_0j6
  · exact n5434_0_0j7
  · exact n5434_0_0j8
  · exact n5434_0_0j9
  · exact n5434_0_0j10
private theorem n5435_0_0j0 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t0
private theorem n5435_0_0j1 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t1
private theorem n5435_0_0j2 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t2
private theorem n5435_0_0j3 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t3
private theorem n5435_0_0j5 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t5
private theorem n5435_0_0j6 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5435_0_0v (fun _ => activeSpan128) n5435_0_0t6
private theorem n5435_0_0j7 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t7
private theorem n5435_0_0j8 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t8
private theorem n5435_0_0j9 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5435_0_0v (by simp) n5435_0_0t9
private theorem n5435_0_0j4 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5435_valid endpointValue5436_valid endpointPass5435_4
private theorem n5435_0_0j10 : SpanFeatureComponent (atomOwner ⟨5435,by decide⟩) 128 (⟨456213851,707788800,by decide,by decide⟩ : ℚ) (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5435_valid endpointValue5436_valid endpointPass5435_10
theorem atomReplay5435 : Numerics.SpanFeatureBounds (atomOwner ⟨5435,by decide⟩) (atomSpan ⟨5435,by decide⟩) (atomLeft ⟨5435,by decide⟩) (atomRight ⟨5435,by decide⟩) := by
  have hs : atomSpan ⟨5435,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5435,by decide⟩ = (⟨456213851,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5435,by decide⟩ = (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5435_0_0j0
  · exact n5435_0_0j1
  · exact n5435_0_0j2
  · exact n5435_0_0j3
  · exact n5435_0_0j4
  · exact n5435_0_0j5
  · exact n5435_0_0j6
  · exact n5435_0_0j7
  · exact n5435_0_0j8
  · exact n5435_0_0j9
  · exact n5435_0_0j10
private theorem n5436_0_0j0 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t0
private theorem n5436_0_0j1 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t1
private theorem n5436_0_0j2 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t2
private theorem n5436_0_0j3 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t3
private theorem n5436_0_0j5 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t5
private theorem n5436_0_0j6 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5436_0_0v (fun _ => activeSpan128) n5436_0_0t6
private theorem n5436_0_0j7 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t7
private theorem n5436_0_0j8 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t8
private theorem n5436_0_0j9 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5436_0_0v (by simp) n5436_0_0t9
private theorem n5436_0_0j4 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5436_valid endpointValue5437_valid endpointPass5436_4
private theorem n5436_0_0j10 : SpanFeatureComponent (atomOwner ⟨5436,by decide⟩) 128 (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) (⟨135176903,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5436_valid endpointValue5437_valid endpointPass5436_10
theorem atomReplay5436 : Numerics.SpanFeatureBounds (atomOwner ⟨5436,by decide⟩) (atomSpan ⟨5436,by decide⟩) (atomLeft ⟨5436,by decide⟩) (atomRight ⟨5436,by decide⟩) := by
  have hs : atomSpan ⟨5436,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5436,by decide⟩ = (⟨29197949491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5436,by decide⟩ = (⟨135176903,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5436_0_0j0
  · exact n5436_0_0j1
  · exact n5436_0_0j2
  · exact n5436_0_0j3
  · exact n5436_0_0j4
  · exact n5436_0_0j5
  · exact n5436_0_0j6
  · exact n5436_0_0j7
  · exact n5436_0_0j8
  · exact n5436_0_0j9
  · exact n5436_0_0j10
private theorem n5437_0_0j0 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t0
private theorem n5437_0_0j1 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t1
private theorem n5437_0_0j2 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t2
private theorem n5437_0_0j3 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t3
private theorem n5437_0_0j5 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t5
private theorem n5437_0_0j6 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5437_0_0v (fun _ => activeSpan128) n5437_0_0t6
private theorem n5437_0_0j7 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t7
private theorem n5437_0_0j8 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t8
private theorem n5437_0_0j9 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5437_0_0v (by simp) n5437_0_0t9
private theorem n5437_0_0j4 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5437_valid endpointValue5438_valid endpointPass5437_4
private theorem n5437_0_0j10 : SpanFeatureComponent (atomOwner ⟨5437,by decide⟩) 128 (⟨135176903,209715200,by decide,by decide⟩ : ℚ) (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5437_valid endpointValue5438_valid endpointPass5437_10
theorem atomReplay5437 : Numerics.SpanFeatureBounds (atomOwner ⟨5437,by decide⟩) (atomSpan ⟨5437,by decide⟩) (atomLeft ⟨5437,by decide⟩) (atomRight ⟨5437,by decide⟩) := by
  have hs : atomSpan ⟨5437,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5437,by decide⟩ = (⟨135176903,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5437,by decide⟩ = (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5437_0_0j0
  · exact n5437_0_0j1
  · exact n5437_0_0j2
  · exact n5437_0_0j3
  · exact n5437_0_0j4
  · exact n5437_0_0j5
  · exact n5437_0_0j6
  · exact n5437_0_0j7
  · exact n5437_0_0j8
  · exact n5437_0_0j9
  · exact n5437_0_0j10
private theorem n5438_0_0j0 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t0
private theorem n5438_0_0j1 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t1
private theorem n5438_0_0j2 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t2
private theorem n5438_0_0j3 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t3
private theorem n5438_0_0j5 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t5
private theorem n5438_0_0j6 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5438_0_0v (fun _ => activeSpan128) n5438_0_0t6
private theorem n5438_0_0j7 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t7
private theorem n5438_0_0j8 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t8
private theorem n5438_0_0j9 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5438_0_0v (by simp) n5438_0_0t9
private theorem n5438_0_0j4 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5438_valid endpointValue5439_valid endpointPass5438_4
private theorem n5438_0_0j10 : SpanFeatureComponent (atomOwner ⟨5438,by decide⟩) 128 (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) (⟨57028769,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5438_valid endpointValue5439_valid endpointPass5438_10
theorem atomReplay5438 : Numerics.SpanFeatureBounds (atomOwner ⟨5438,by decide⟩) (atomSpan ⟨5438,by decide⟩) (atomLeft ⟨5438,by decide⟩) (atomRight ⟨5438,by decide⟩) := by
  have hs : atomSpan ⟨5438,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5438,by decide⟩ = (⟨29198471129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5438,by decide⟩ = (⟨57028769,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5438_0_0j0
  · exact n5438_0_0j1
  · exact n5438_0_0j2
  · exact n5438_0_0j3
  · exact n5438_0_0j4
  · exact n5438_0_0j5
  · exact n5438_0_0j6
  · exact n5438_0_0j7
  · exact n5438_0_0j8
  · exact n5438_0_0j9
  · exact n5438_0_0j10
private theorem n5439_0_0j0 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t0
private theorem n5439_0_0j1 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t1
private theorem n5439_0_0j2 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t2
private theorem n5439_0_0j3 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t3
private theorem n5439_0_0j5 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t5
private theorem n5439_0_0j6 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5439_0_0v (fun _ => activeSpan128) n5439_0_0t6
private theorem n5439_0_0j7 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t7
private theorem n5439_0_0j8 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t8
private theorem n5439_0_0j9 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5439_0_0v (by simp) n5439_0_0t9
private theorem n5439_0_0j4 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5439_valid endpointValue5440_valid endpointPass5439_4
private theorem n5439_0_0j10 : SpanFeatureComponent (atomOwner ⟨5439,by decide⟩) 128 (⟨57028769,88473600,by decide,by decide⟩ : ℚ) (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5439_valid endpointValue5440_valid endpointPass5439_10
theorem atomReplay5439 : Numerics.SpanFeatureBounds (atomOwner ⟨5439,by decide⟩) (atomSpan ⟨5439,by decide⟩) (atomLeft ⟨5439,by decide⟩) (atomRight ⟨5439,by decide⟩) := by
  have hs : atomSpan ⟨5439,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5439,by decide⟩ = (⟨57028769,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5439,by decide⟩ = (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5439_0_0j0
  · exact n5439_0_0j1
  · exact n5439_0_0j2
  · exact n5439_0_0j3
  · exact n5439_0_0j4
  · exact n5439_0_0j5
  · exact n5439_0_0j6
  · exact n5439_0_0j7
  · exact n5439_0_0j8
  · exact n5439_0_0j9
  · exact n5439_0_0j10

theorem replayPart169 : CoversIndices AtomReplayed 5408 5440 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5408 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5408
  · intro h
    exact atomReplay5409
  · intro h
    exact atomReplay5410
  · intro h
    exact atomReplay5411
  · intro h
    exact atomReplay5412
  · intro h
    exact atomReplay5413
  · intro h
    exact atomReplay5414
  · intro h
    exact atomReplay5415
  · intro h
    exact atomReplay5416
  · intro h
    exact atomReplay5417
  · intro h
    exact atomReplay5418
  · intro h
    exact atomReplay5419
  · intro h
    exact atomReplay5420
  · intro h
    exact atomReplay5421
  · intro h
    exact atomReplay5422
  · intro h
    exact atomReplay5423
  · intro h
    exact atomReplay5424
  · intro h
    exact atomReplay5425
  · intro h
    exact atomReplay5426
  · intro h
    exact atomReplay5427
  · intro h
    exact atomReplay5428
  · intro h
    exact atomReplay5429
  · intro h
    exact atomReplay5430
  · intro h
    exact atomReplay5431
  · intro h
    exact atomReplay5432
  · intro h
    exact atomReplay5433
  · intro h
    exact atomReplay5434
  · intro h
    exact atomReplay5435
  · intro h
    exact atomReplay5436
  · intro h
    exact atomReplay5437
  · intro h
    exact atomReplay5438
  · intro h
    exact atomReplay5439
end Frankl.CertificateFeature
