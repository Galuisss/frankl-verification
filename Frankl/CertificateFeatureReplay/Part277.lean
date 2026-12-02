import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part277
import Frankl.CertificateFeatureReplay.Part275
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8864_0_0j0 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t0
private theorem n8864_0_0j1 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t1
private theorem n8864_0_0j2 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t2
private theorem n8864_0_0j3 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t3
private theorem n8864_0_0j5 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t5
private theorem n8864_0_0j6 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8864_0_0v (fun _ => activeSpan134) n8864_0_0t6
private theorem n8864_0_0j7 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t7
private theorem n8864_0_0j8 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t8
private theorem n8864_0_0j9 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8864_0_0v (by simp) n8864_0_0t9
private theorem n8864_0_0j4 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8864_valid endpointValue8865_valid endpointPass8864_4
private theorem n8864_0_0j10 : SpanFeatureComponent (atomOwner ⟨8864,by decide⟩) 134 (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) (⟨19031791,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8864_valid endpointValue8865_valid endpointPass8864_10
theorem atomReplay8864 : Numerics.SpanFeatureBounds (atomOwner ⟨8864,by decide⟩) (atomSpan ⟨8864,by decide⟩) (atomLeft ⟨8864,by decide⟩) (atomRight ⟨8864,by decide⟩) := by
  have hs : atomSpan ⟨8864,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8864,by decide⟩ = (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8864,by decide⟩ = (⟨19031791,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8864_0_0j0
  · exact n8864_0_0j1
  · exact n8864_0_0j2
  · exact n8864_0_0j3
  · exact n8864_0_0j4
  · exact n8864_0_0j5
  · exact n8864_0_0j6
  · exact n8864_0_0j7
  · exact n8864_0_0j8
  · exact n8864_0_0j9
  · exact n8864_0_0j10
private theorem n8865_0_0j0 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t0
private theorem n8865_0_0j1 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t1
private theorem n8865_0_0j2 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t2
private theorem n8865_0_0j3 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t3
private theorem n8865_0_0j5 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t5
private theorem n8865_0_0j6 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8865_0_0v (fun _ => activeSpan134) n8865_0_0t6
private theorem n8865_0_0j7 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t7
private theorem n8865_0_0j8 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t8
private theorem n8865_0_0j9 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8865_0_0v (by simp) n8865_0_0t9
private theorem n8865_0_0j4 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8865_valid endpointValue8866_valid endpointPass8865_4
private theorem n8865_0_0j10 : SpanFeatureComponent (atomOwner ⟨8865,by decide⟩) 134 (⟨19031791,28311552,by decide,by decide⟩ : ℚ) (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8865_valid endpointValue8866_valid endpointPass8865_10
theorem atomReplay8865 : Numerics.SpanFeatureBounds (atomOwner ⟨8865,by decide⟩) (atomSpan ⟨8865,by decide⟩) (atomLeft ⟨8865,by decide⟩) (atomRight ⟨8865,by decide⟩) := by
  have hs : atomSpan ⟨8865,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8865,by decide⟩ = (⟨19031791,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8865,by decide⟩ = (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8865_0_0j0
  · exact n8865_0_0j1
  · exact n8865_0_0j2
  · exact n8865_0_0j3
  · exact n8865_0_0j4
  · exact n8865_0_0j5
  · exact n8865_0_0j6
  · exact n8865_0_0j7
  · exact n8865_0_0j8
  · exact n8865_0_0j9
  · exact n8865_0_0j10
private theorem n8866_0_0j0 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t0
private theorem n8866_0_0j1 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t1
private theorem n8866_0_0j2 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t2
private theorem n8866_0_0j3 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t3
private theorem n8866_0_0j5 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t5
private theorem n8866_0_0j6 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8866_0_0v (fun _ => activeSpan134) n8866_0_0t6
private theorem n8866_0_0j7 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t7
private theorem n8866_0_0j8 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t8
private theorem n8866_0_0j9 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8866_0_0v (by simp) n8866_0_0t9
private theorem n8866_0_0j4 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8866_valid endpointValue8867_valid endpointPass8866_4
private theorem n8866_0_0j10 : SpanFeatureComponent (atomOwner ⟨8866,by decide⟩) 134 (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8866_valid endpointValue8867_valid endpointPass8866_10
theorem atomReplay8866 : Numerics.SpanFeatureBounds (atomOwner ⟨8866,by decide⟩) (atomSpan ⟨8866,by decide⟩) (atomLeft ⟨8866,by decide⟩) (atomRight ⟨8866,by decide⟩) := by
  have hs : atomSpan ⟨8866,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8866,by decide⟩ = (⟨1127826137,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8866,by decide⟩ = (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8866_0_0j0
  · exact n8866_0_0j1
  · exact n8866_0_0j2
  · exact n8866_0_0j3
  · exact n8866_0_0j4
  · exact n8866_0_0j5
  · exact n8866_0_0j6
  · exact n8866_0_0j7
  · exact n8866_0_0j8
  · exact n8866_0_0j9
  · exact n8866_0_0j10
private theorem n8867_0_0j0 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t0
private theorem n8867_0_0j1 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t1
private theorem n8867_0_0j2 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t2
private theorem n8867_0_0j3 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t3
private theorem n8867_0_0j5 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t5
private theorem n8867_0_0j6 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8867_0_0v (fun _ => activeSpan134) n8867_0_0t6
private theorem n8867_0_0j7 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t7
private theorem n8867_0_0j8 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t8
private theorem n8867_0_0j9 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8867_0_0v (by simp) n8867_0_0t9
private theorem n8867_0_0j4 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8867_valid endpointValue8868_valid endpointPass8867_4
private theorem n8867_0_0j10 : SpanFeatureComponent (atomOwner ⟨8867,by decide⟩) 134 (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8867_valid endpointValue8868_valid endpointPass8867_10
theorem atomReplay8867 : Numerics.SpanFeatureBounds (atomOwner ⟨8867,by decide⟩) (atomSpan ⟨8867,by decide⟩) (atomLeft ⟨8867,by decide⟩) (atomRight ⟨8867,by decide⟩) := by
  have hs : atomSpan ⟨8867,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8867,by decide⟩ = (⟨761293649,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8867,by decide⟩ = (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8867_0_0j0
  · exact n8867_0_0j1
  · exact n8867_0_0j2
  · exact n8867_0_0j3
  · exact n8867_0_0j4
  · exact n8867_0_0j5
  · exact n8867_0_0j6
  · exact n8867_0_0j7
  · exact n8867_0_0j8
  · exact n8867_0_0j9
  · exact n8867_0_0j10
private theorem n8868_0_0j0 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t0
private theorem n8868_0_0j1 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t1
private theorem n8868_0_0j2 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t2
private theorem n8868_0_0j3 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t3
private theorem n8868_0_0j5 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t5
private theorem n8868_0_0j6 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8868_0_0v (fun _ => activeSpan134) n8868_0_0t6
private theorem n8868_0_0j7 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t7
private theorem n8868_0_0j8 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t8
private theorem n8868_0_0j9 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8868_0_0v (by simp) n8868_0_0t9
private theorem n8868_0_0j4 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8868_valid endpointValue8869_valid endpointPass8868_4
private theorem n8868_0_0j10 : SpanFeatureComponent (atomOwner ⟨8868,by decide⟩) 134 (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) (⟨2202881,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8868_valid endpointValue8869_valid endpointPass8868_10
theorem atomReplay8868 : Numerics.SpanFeatureBounds (atomOwner ⟨8868,by decide⟩) (atomSpan ⟨8868,by decide⟩) (atomLeft ⟨8868,by decide⟩) (atomRight ⟨8868,by decide⟩) := by
  have hs : atomSpan ⟨8868,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8868,by decide⟩ = (⟨30452186377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8868,by decide⟩ = (⟨2202881,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8868_0_0j0
  · exact n8868_0_0j1
  · exact n8868_0_0j2
  · exact n8868_0_0j3
  · exact n8868_0_0j4
  · exact n8868_0_0j5
  · exact n8868_0_0j6
  · exact n8868_0_0j7
  · exact n8868_0_0j8
  · exact n8868_0_0j9
  · exact n8868_0_0j10
private theorem n8869_0_0j0 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t0
private theorem n8869_0_0j1 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t1
private theorem n8869_0_0j2 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t2
private theorem n8869_0_0j3 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t3
private theorem n8869_0_0j5 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t5
private theorem n8869_0_0j6 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8869_0_0v (fun _ => activeSpan134) n8869_0_0t6
private theorem n8869_0_0j7 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t7
private theorem n8869_0_0j8 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t8
private theorem n8869_0_0j9 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8869_0_0v (by simp) n8869_0_0t9
private theorem n8869_0_0j4 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8869_valid endpointValue8870_valid endpointPass8869_4
private theorem n8869_0_0j10 : SpanFeatureComponent (atomOwner ⟨8869,by decide⟩) 134 (⟨2202881,3276800,by decide,by decide⟩ : ℚ) (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8869_valid endpointValue8870_valid endpointPass8869_10
theorem atomReplay8869 : Numerics.SpanFeatureBounds (atomOwner ⟨8869,by decide⟩) (atomSpan ⟨8869,by decide⟩) (atomLeft ⟨8869,by decide⟩) (atomRight ⟨8869,by decide⟩) := by
  have hs : atomSpan ⟨8869,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8869,by decide⟩ = (⟨2202881,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8869,by decide⟩ = (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8869_0_0j0
  · exact n8869_0_0j1
  · exact n8869_0_0j2
  · exact n8869_0_0j3
  · exact n8869_0_0j4
  · exact n8869_0_0j5
  · exact n8869_0_0j6
  · exact n8869_0_0j7
  · exact n8869_0_0j8
  · exact n8869_0_0j9
  · exact n8869_0_0j10
private theorem n8870_0_0j0 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t0
private theorem n8870_0_0j1 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t1
private theorem n8870_0_0j2 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t2
private theorem n8870_0_0j3 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t3
private theorem n8870_0_0j5 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t5
private theorem n8870_0_0j6 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8870_0_0v (fun _ => activeSpan134) n8870_0_0t6
private theorem n8870_0_0j7 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t7
private theorem n8870_0_0j8 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t8
private theorem n8870_0_0j9 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8870_0_0v (by simp) n8870_0_0t9
private theorem n8870_0_0j4 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8870_valid endpointValue8871_valid endpointPass8870_4
private theorem n8870_0_0j10 : SpanFeatureComponent (atomOwner ⟨8870,by decide⟩) 134 (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8870_valid endpointValue8871_valid endpointPass8870_10
theorem atomReplay8870 : Numerics.SpanFeatureBounds (atomOwner ⟨8870,by decide⟩) (atomSpan ⟨8870,by decide⟩) (atomLeft ⟨8870,by decide⟩) (atomRight ⟨8870,by decide⟩) := by
  have hs : atomSpan ⟨8870,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8870,by decide⟩ = (⟨6090613531,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8870,by decide⟩ = (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8870_0_0j0
  · exact n8870_0_0j1
  · exact n8870_0_0j2
  · exact n8870_0_0j3
  · exact n8870_0_0j4
  · exact n8870_0_0j5
  · exact n8870_0_0j6
  · exact n8870_0_0j7
  · exact n8870_0_0j8
  · exact n8870_0_0j9
  · exact n8870_0_0j10
private theorem n8871_0_0j0 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t0
private theorem n8871_0_0j1 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t1
private theorem n8871_0_0j2 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t2
private theorem n8871_0_0j3 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t3
private theorem n8871_0_0j5 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t5
private theorem n8871_0_0j6 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8871_0_0v (fun _ => activeSpan134) n8871_0_0t6
private theorem n8871_0_0j7 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t7
private theorem n8871_0_0j8 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t8
private theorem n8871_0_0j9 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8871_0_0v (by simp) n8871_0_0t9
private theorem n8871_0_0j4 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8871_valid endpointValue8872_valid endpointPass8871_4
private theorem n8871_0_0j10 : SpanFeatureComponent (atomOwner ⟨8871,by decide⟩) 134 (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) (⟨225584811,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8871_valid endpointValue8872_valid endpointPass8871_10
theorem atomReplay8871 : Numerics.SpanFeatureBounds (atomOwner ⟨8871,by decide⟩) (atomSpan ⟨8871,by decide⟩) (atomLeft ⟨8871,by decide⟩) (atomRight ⟨8871,by decide⟩) := by
  have hs : atomSpan ⟨8871,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8871,by decide⟩ = (⟨3806688563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8871,by decide⟩ = (⟨225584811,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8871_0_0j0
  · exact n8871_0_0j1
  · exact n8871_0_0j2
  · exact n8871_0_0j3
  · exact n8871_0_0j4
  · exact n8871_0_0j5
  · exact n8871_0_0j6
  · exact n8871_0_0j7
  · exact n8871_0_0j8
  · exact n8871_0_0j9
  · exact n8871_0_0j10
private theorem n8872_0_0j0 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t0
private theorem n8872_0_0j1 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t1
private theorem n8872_0_0j2 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t2
private theorem n8872_0_0j3 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t3
private theorem n8872_0_0j5 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t5
private theorem n8872_0_0j6 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8872_0_0v (fun _ => activeSpan134) n8872_0_0t6
private theorem n8872_0_0j7 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t7
private theorem n8872_0_0j8 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t8
private theorem n8872_0_0j9 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8872_0_0v (by simp) n8872_0_0t9
private theorem n8872_0_0j4 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8872_valid endpointValue8873_valid endpointPass8872_4
private theorem n8872_0_0j10 : SpanFeatureComponent (atomOwner ⟨8872,by decide⟩) 134 (⟨225584811,335544320,by decide,by decide⟩ : ℚ) (⟨475849853,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8872_valid endpointValue8873_valid endpointPass8872_10
theorem atomReplay8872 : Numerics.SpanFeatureBounds (atomOwner ⟨8872,by decide⟩) (atomSpan ⟨8872,by decide⟩) (atomLeft ⟨8872,by decide⟩) (atomRight ⟨8872,by decide⟩) := by
  have hs : atomSpan ⟨8872,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8872,by decide⟩ = (⟨225584811,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8872,by decide⟩ = (⟨475849853,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8872_0_0j0
  · exact n8872_0_0j1
  · exact n8872_0_0j2
  · exact n8872_0_0j3
  · exact n8872_0_0j4
  · exact n8872_0_0j5
  · exact n8872_0_0j6
  · exact n8872_0_0j7
  · exact n8872_0_0j8
  · exact n8872_0_0j9
  · exact n8872_0_0j10
private theorem n8873_0_0j0 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t0
private theorem n8873_0_0j1 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t1
private theorem n8873_0_0j2 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t2
private theorem n8873_0_0j3 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t3
private theorem n8873_0_0j5 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t5
private theorem n8873_0_0j6 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8873_0_0v (fun _ => activeSpan134) n8873_0_0t6
private theorem n8873_0_0j7 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t7
private theorem n8873_0_0j8 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t8
private theorem n8873_0_0j9 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8873_0_0v (by simp) n8873_0_0t9
private theorem n8873_0_0j4 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8873_valid endpointValue8874_valid endpointPass8873_4
private theorem n8873_0_0j10 : SpanFeatureComponent (atomOwner ⟨8873,by decide⟩) 134 (⟨475849853,707788800,by decide,by decide⟩ : ℚ) (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8873_valid endpointValue8874_valid endpointPass8873_10
theorem atomReplay8873 : Numerics.SpanFeatureBounds (atomOwner ⟨8873,by decide⟩) (atomSpan ⟨8873,by decide⟩) (atomLeft ⟨8873,by decide⟩) (atomRight ⟨8873,by decide⟩) := by
  have hs : atomSpan ⟨8873,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8873,by decide⟩ = (⟨475849853,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8873,by decide⟩ = (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8873_0_0j0
  · exact n8873_0_0j1
  · exact n8873_0_0j2
  · exact n8873_0_0j3
  · exact n8873_0_0j4
  · exact n8873_0_0j5
  · exact n8873_0_0j6
  · exact n8873_0_0j7
  · exact n8873_0_0j8
  · exact n8873_0_0j9
  · exact n8873_0_0j10
private theorem n8874_0_0j0 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t0
private theorem n8874_0_0j1 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t1
private theorem n8874_0_0j2 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t2
private theorem n8874_0_0j3 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t3
private theorem n8874_0_0j5 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t5
private theorem n8874_0_0j6 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8874_0_0v (fun _ => activeSpan134) n8874_0_0t6
private theorem n8874_0_0j7 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t7
private theorem n8874_0_0j8 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t8
private theorem n8874_0_0j9 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8874_0_0v (by simp) n8874_0_0t9
private theorem n8874_0_0j4 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8874_valid endpointValue8875_valid endpointPass8874_4
private theorem n8874_0_0j10 : SpanFeatureComponent (atomOwner ⟨8874,by decide⟩) 134 (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) (⟨28199327,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8874_valid endpointValue8875_valid endpointPass8874_10
theorem atomReplay8874 : Numerics.SpanFeatureBounds (atomOwner ⟨8874,by decide⟩) (atomSpan ⟨8874,by decide⟩) (atomLeft ⟨8874,by decide⟩) (atomRight ⟨8874,by decide⟩) := by
  have hs : atomSpan ⟨8874,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8874,by decide⟩ = (⟨30454831819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8874,by decide⟩ = (⟨28199327,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8874_0_0j0
  · exact n8874_0_0j1
  · exact n8874_0_0j2
  · exact n8874_0_0j3
  · exact n8874_0_0j4
  · exact n8874_0_0j5
  · exact n8874_0_0j6
  · exact n8874_0_0j7
  · exact n8874_0_0j8
  · exact n8874_0_0j9
  · exact n8874_0_0j10
private theorem n8875_0_0j0 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t0
private theorem n8875_0_0j1 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t1
private theorem n8875_0_0j2 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t2
private theorem n8875_0_0j3 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t3
private theorem n8875_0_0j5 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t5
private theorem n8875_0_0j6 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8875_0_0v (fun _ => activeSpan134) n8875_0_0t6
private theorem n8875_0_0j7 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t7
private theorem n8875_0_0j8 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t8
private theorem n8875_0_0j9 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8875_0_0v (by simp) n8875_0_0t9
private theorem n8875_0_0j4 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8875_valid endpointValue8876_valid endpointPass8875_4
private theorem n8875_0_0j10 : SpanFeatureComponent (atomOwner ⟨8875,by decide⟩) 134 (⟨28199327,41943040,by decide,by decide⟩ : ℚ) (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8875_valid endpointValue8876_valid endpointPass8875_10
theorem atomReplay8875 : Numerics.SpanFeatureBounds (atomOwner ⟨8875,by decide⟩) (atomSpan ⟨8875,by decide⟩) (atomLeft ⟨8875,by decide⟩) (atomRight ⟨8875,by decide⟩) := by
  have hs : atomSpan ⟨8875,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8875,by decide⟩ = (⟨28199327,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8875,by decide⟩ = (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8875_0_0j0
  · exact n8875_0_0j1
  · exact n8875_0_0j2
  · exact n8875_0_0j3
  · exact n8875_0_0j4
  · exact n8875_0_0j5
  · exact n8875_0_0j6
  · exact n8875_0_0j7
  · exact n8875_0_0j8
  · exact n8875_0_0j9
  · exact n8875_0_0j10
private theorem n8876_0_0j0 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t0
private theorem n8876_0_0j1 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t1
private theorem n8876_0_0j2 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t2
private theorem n8876_0_0j3 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t3
private theorem n8876_0_0j5 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t5
private theorem n8876_0_0j6 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8876_0_0v (fun _ => activeSpan134) n8876_0_0t6
private theorem n8876_0_0j7 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t7
private theorem n8876_0_0j8 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t8
private theorem n8876_0_0j9 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8876_0_0v (by simp) n8876_0_0t9
private theorem n8876_0_0j4 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8876_valid endpointValue8877_valid endpointPass8876_4
private theorem n8876_0_0j10 : SpanFeatureComponent (atomOwner ⟨8876,by decide⟩) 134 (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) (⟨1487117,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8876_valid endpointValue8877_valid endpointPass8876_10
theorem atomReplay8876 : Numerics.SpanFeatureBounds (atomOwner ⟨8876,by decide⟩) (atomSpan ⟨8876,by decide⟩) (atomLeft ⟨8876,by decide⟩) (atomRight ⟨8876,by decide⟩) := by
  have hs : atomSpan ⟨8876,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8876,by decide⟩ = (⟨30455714609,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8876,by decide⟩ = (⟨1487117,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8876_0_0j0
  · exact n8876_0_0j1
  · exact n8876_0_0j2
  · exact n8876_0_0j3
  · exact n8876_0_0j4
  · exact n8876_0_0j5
  · exact n8876_0_0j6
  · exact n8876_0_0j7
  · exact n8876_0_0j8
  · exact n8876_0_0j9
  · exact n8876_0_0j10
private theorem n8877_0_0j0 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t0
private theorem n8877_0_0j1 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t1
private theorem n8877_0_0j2 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t2
private theorem n8877_0_0j3 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t3
private theorem n8877_0_0j5 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t5
private theorem n8877_0_0j6 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8877_0_0v (fun _ => activeSpan134) n8877_0_0t6
private theorem n8877_0_0j7 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t7
private theorem n8877_0_0j8 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t8
private theorem n8877_0_0j9 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8877_0_0v (by simp) n8877_0_0t9
private theorem n8877_0_0j4 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8877_valid endpointValue8878_valid endpointPass8877_4
private theorem n8877_0_0j10 : SpanFeatureComponent (atomOwner ⟨8877,by decide⟩) 134 (⟨1487117,2211840,by decide,by decide⟩ : ℚ) (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8877_valid endpointValue8878_valid endpointPass8877_10
theorem atomReplay8877 : Numerics.SpanFeatureBounds (atomOwner ⟨8877,by decide⟩) (atomSpan ⟨8877,by decide⟩) (atomLeft ⟨8877,by decide⟩) (atomRight ⟨8877,by decide⟩) := by
  have hs : atomSpan ⟨8877,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8877,by decide⟩ = (⟨1487117,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8877,by decide⟩ = (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8877_0_0j0
  · exact n8877_0_0j1
  · exact n8877_0_0j2
  · exact n8877_0_0j3
  · exact n8877_0_0j4
  · exact n8877_0_0j5
  · exact n8877_0_0j6
  · exact n8877_0_0j7
  · exact n8877_0_0j8
  · exact n8877_0_0j9
  · exact n8877_0_0j10
private theorem n8878_0_0j0 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t0
private theorem n8878_0_0j1 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t1
private theorem n8878_0_0j2 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t2
private theorem n8878_0_0j3 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t3
private theorem n8878_0_0j5 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t5
private theorem n8878_0_0j6 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8878_0_0v (fun _ => activeSpan134) n8878_0_0t6
private theorem n8878_0_0j7 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t7
private theorem n8878_0_0j8 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t8
private theorem n8878_0_0j9 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8878_0_0v (by simp) n8878_0_0t9
private theorem n8878_0_0j4 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8878_valid endpointValue8879_valid endpointPass8878_4
private theorem n8878_0_0j10 : SpanFeatureComponent (atomOwner ⟨8878,by decide⟩) 134 (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8878_valid endpointValue8879_valid endpointPass8878_10
theorem atomReplay8878 : Numerics.SpanFeatureBounds (atomOwner ⟨8878,by decide⟩) (atomSpan ⟨8878,by decide⟩) (atomLeft ⟨8878,by decide⟩) (atomRight ⟨8878,by decide⟩) := by
  have hs : atomSpan ⟨8878,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8878,by decide⟩ = (⟨1128022141,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8878,by decide⟩ = (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8878_0_0j0
  · exact n8878_0_0j1
  · exact n8878_0_0j2
  · exact n8878_0_0j3
  · exact n8878_0_0j4
  · exact n8878_0_0j5
  · exact n8878_0_0j6
  · exact n8878_0_0j7
  · exact n8878_0_0j8
  · exact n8878_0_0j9
  · exact n8878_0_0j10
private theorem n8879_0_0j0 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t0
private theorem n8879_0_0j1 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t1
private theorem n8879_0_0j2 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t2
private theorem n8879_0_0j3 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t3
private theorem n8879_0_0j5 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t5
private theorem n8879_0_0j6 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8879_0_0v (fun _ => activeSpan134) n8879_0_0t6
private theorem n8879_0_0j7 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t7
private theorem n8879_0_0j8 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t8
private theorem n8879_0_0j9 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8879_0_0v (by simp) n8879_0_0t9
private theorem n8879_0_0j4 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8879_valid endpointValue8880_valid endpointPass8879_4
private theorem n8879_0_0j10 : SpanFeatureComponent (atomOwner ⟨8879,by decide⟩) 134 (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8879_valid endpointValue8880_valid endpointPass8879_10
theorem atomReplay8879 : Numerics.SpanFeatureBounds (atomOwner ⟨8879,by decide⟩) (atomSpan ⟨8879,by decide⟩) (atomLeft ⟨8879,by decide⟩) (atomRight ⟨8879,by decide⟩) := by
  have hs : atomSpan ⟨8879,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8879,by decide⟩ = (⟨3807129943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8879,by decide⟩ = (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8879_0_0j0
  · exact n8879_0_0j1
  · exact n8879_0_0j2
  · exact n8879_0_0j3
  · exact n8879_0_0j4
  · exact n8879_0_0j5
  · exact n8879_0_0j6
  · exact n8879_0_0j7
  · exact n8879_0_0j8
  · exact n8879_0_0j9
  · exact n8879_0_0j10
private theorem n8880_0_0j0 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t0
private theorem n8880_0_0j1 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t1
private theorem n8880_0_0j2 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t2
private theorem n8880_0_0j3 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t3
private theorem n8880_0_0j5 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t5
private theorem n8880_0_0j6 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8880_0_0v (fun _ => activeSpan134) n8880_0_0t6
private theorem n8880_0_0j7 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t7
private theorem n8880_0_0j8 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t8
private theorem n8880_0_0j9 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8880_0_0v (by simp) n8880_0_0t9
private theorem n8880_0_0j4 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8880_valid endpointValue8881_valid endpointPass8880_4
private theorem n8880_0_0j10 : SpanFeatureComponent (atomOwner ⟨8880,by decide⟩) 134 (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) (⟨17626113,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8880_valid endpointValue8881_valid endpointPass8880_10
theorem atomReplay8880 : Numerics.SpanFeatureBounds (atomOwner ⟨8880,by decide⟩) (atomSpan ⟨8880,by decide⟩) (atomLeft ⟨8880,by decide⟩) (atomRight ⟨8880,by decide⟩) := by
  have hs : atomSpan ⟨8880,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8880,by decide⟩ = (⟨6091496273,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8880,by decide⟩ = (⟨17626113,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8880_0_0j0
  · exact n8880_0_0j1
  · exact n8880_0_0j2
  · exact n8880_0_0j3
  · exact n8880_0_0j4
  · exact n8880_0_0j5
  · exact n8880_0_0j6
  · exact n8880_0_0j7
  · exact n8880_0_0j8
  · exact n8880_0_0j9
  · exact n8880_0_0j10
private theorem n8881_0_0j0 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t0
private theorem n8881_0_0j1 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t1
private theorem n8881_0_0j2 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t2
private theorem n8881_0_0j3 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t3
private theorem n8881_0_0j5 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t5
private theorem n8881_0_0j6 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8881_0_0v (fun _ => activeSpan134) n8881_0_0t6
private theorem n8881_0_0j7 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t7
private theorem n8881_0_0j8 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t8
private theorem n8881_0_0j9 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8881_0_0v (by simp) n8881_0_0t9
private theorem n8881_0_0j4 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8881_valid endpointValue8882_valid endpointPass8881_4
private theorem n8881_0_0j10 : SpanFeatureComponent (atomOwner ⟨8881,by decide⟩) 134 (⟨17626113,26214400,by decide,by decide⟩ : ℚ) (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8881_valid endpointValue8882_valid endpointPass8881_10
theorem atomReplay8881 : Numerics.SpanFeatureBounds (atomOwner ⟨8881,by decide⟩) (atomSpan ⟨8881,by decide⟩) (atomLeft ⟨8881,by decide⟩) (atomRight ⟨8881,by decide⟩) := by
  have hs : atomSpan ⟨8881,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8881,by decide⟩ = (⟨17626113,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8881,by decide⟩ = (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8881_0_0j0
  · exact n8881_0_0j1
  · exact n8881_0_0j2
  · exact n8881_0_0j3
  · exact n8881_0_0j4
  · exact n8881_0_0j5
  · exact n8881_0_0j6
  · exact n8881_0_0j7
  · exact n8881_0_0j8
  · exact n8881_0_0j9
  · exact n8881_0_0j10
private theorem n8882_0_0j0 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t0
private theorem n8882_0_0j1 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t1
private theorem n8882_0_0j2 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t2
private theorem n8882_0_0j3 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t3
private theorem n8882_0_0j5 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t5
private theorem n8882_0_0j6 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8882_0_0v (fun _ => activeSpan134) n8882_0_0t6
private theorem n8882_0_0j7 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t7
private theorem n8882_0_0j8 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t8
private theorem n8882_0_0j9 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8882_0_0v (by simp) n8882_0_0t9
private theorem n8882_0_0j4 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8882_valid endpointValue8883_valid endpointPass8882_4
private theorem n8882_0_0j10 : SpanFeatureComponent (atomOwner ⟨8882,by decide⟩) 134 (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8882_valid endpointValue8883_valid endpointPass8882_10
theorem atomReplay8882 : Numerics.SpanFeatureBounds (atomOwner ⟨8882,by decide⟩) (atomSpan ⟨8882,by decide⟩) (atomLeft ⟨8882,by decide⟩) (atomRight ⟨8882,by decide⟩) := by
  have hs : atomSpan ⟨8882,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8882,by decide⟩ = (⟨6091673047,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8882,by decide⟩ = (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8882_0_0j0
  · exact n8882_0_0j1
  · exact n8882_0_0j2
  · exact n8882_0_0j3
  · exact n8882_0_0j4
  · exact n8882_0_0j5
  · exact n8882_0_0j6
  · exact n8882_0_0j7
  · exact n8882_0_0j8
  · exact n8882_0_0j9
  · exact n8882_0_0j10
private theorem n8883_0_0j0 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t0
private theorem n8883_0_0j1 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t1
private theorem n8883_0_0j2 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t2
private theorem n8883_0_0j3 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t3
private theorem n8883_0_0j5 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t5
private theorem n8883_0_0j6 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8883_0_0v (fun _ => activeSpan134) n8883_0_0t6
private theorem n8883_0_0j7 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t7
private theorem n8883_0_0j8 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t8
private theorem n8883_0_0j9 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8883_0_0v (by simp) n8883_0_0t9
private theorem n8883_0_0j4 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8883_valid endpointValue8884_valid endpointPass8883_4
private theorem n8883_0_0j10 : SpanFeatureComponent (atomOwner ⟨8883,by decide⟩) 134 (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8883_valid endpointValue8884_valid endpointPass8883_10
theorem atomReplay8883 : Numerics.SpanFeatureBounds (atomOwner ⟨8883,by decide⟩) (atomSpan ⟨8883,by decide⟩) (atomLeft ⟨8883,by decide⟩) (atomRight ⟨8883,by decide⟩) := by
  have hs : atomSpan ⟨8883,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8883,by decide⟩ = (⟨3807350909,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8883,by decide⟩ = (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8883_0_0j0
  · exact n8883_0_0j1
  · exact n8883_0_0j2
  · exact n8883_0_0j3
  · exact n8883_0_0j4
  · exact n8883_0_0j5
  · exact n8883_0_0j6
  · exact n8883_0_0j7
  · exact n8883_0_0j8
  · exact n8883_0_0j9
  · exact n8883_0_0j10
private theorem n8884_0_0j0 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t0
private theorem n8884_0_0j1 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t1
private theorem n8884_0_0j2 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t2
private theorem n8884_0_0j3 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t3
private theorem n8884_0_0j5 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t5
private theorem n8884_0_0j6 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8884_0_0v (fun _ => activeSpan134) n8884_0_0t6
private theorem n8884_0_0j7 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t7
private theorem n8884_0_0j8 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t8
private theorem n8884_0_0j9 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8884_0_0v (by simp) n8884_0_0t9
private theorem n8884_0_0j4 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8884_valid endpointValue8885_valid endpointPass8884_4
private theorem n8884_0_0j10 : SpanFeatureComponent (atomOwner ⟨8884,by decide⟩) 134 (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) (⟨11898317,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8884_valid endpointValue8885_valid endpointPass8884_10
theorem atomReplay8884 : Numerics.SpanFeatureBounds (atomOwner ⟨8884,by decide⟩) (atomSpan ⟨8884,by decide⟩) (atomLeft ⟨8884,by decide⟩) (atomRight ⟨8884,by decide⟩) := by
  have hs : atomSpan ⟨8884,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8884,by decide⟩ = (⟨1128120347,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8884,by decide⟩ = (⟨11898317,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8884_0_0j0
  · exact n8884_0_0j1
  · exact n8884_0_0j2
  · exact n8884_0_0j3
  · exact n8884_0_0j4
  · exact n8884_0_0j5
  · exact n8884_0_0j6
  · exact n8884_0_0j7
  · exact n8884_0_0j8
  · exact n8884_0_0j9
  · exact n8884_0_0j10
private theorem n8885_0_0j0 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t0
private theorem n8885_0_0j1 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t1
private theorem n8885_0_0j2 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t2
private theorem n8885_0_0j3 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t3
private theorem n8885_0_0j5 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t5
private theorem n8885_0_0j6 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8885_0_0v (fun _ => activeSpan134) n8885_0_0t6
private theorem n8885_0_0j7 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t7
private theorem n8885_0_0j8 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t8
private theorem n8885_0_0j9 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8885_0_0v (by simp) n8885_0_0t9
private theorem n8885_0_0j4 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8885_valid endpointValue8886_valid endpointPass8885_4
private theorem n8885_0_0j10 : SpanFeatureComponent (atomOwner ⟨8885,by decide⟩) 134 (⟨11898317,17694720,by decide,by decide⟩ : ℚ) (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8885_valid endpointValue8886_valid endpointPass8885_10
theorem atomReplay8885 : Numerics.SpanFeatureBounds (atomOwner ⟨8885,by decide⟩) (atomSpan ⟨8885,by decide⟩) (atomLeft ⟨8885,by decide⟩) (atomRight ⟨8885,by decide⟩) := by
  have hs : atomSpan ⟨8885,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8885,by decide⟩ = (⟨11898317,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8885,by decide⟩ = (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8885_0_0j0
  · exact n8885_0_0j1
  · exact n8885_0_0j2
  · exact n8885_0_0j3
  · exact n8885_0_0j4
  · exact n8885_0_0j5
  · exact n8885_0_0j6
  · exact n8885_0_0j7
  · exact n8885_0_0j8
  · exact n8885_0_0j9
  · exact n8885_0_0j10
private theorem n8886_0_0j0 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t0
private theorem n8886_0_0j1 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t1
private theorem n8886_0_0j2 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t2
private theorem n8886_0_0j3 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t3
private theorem n8886_0_0j5 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t5
private theorem n8886_0_0j6 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8886_0_0v (fun _ => activeSpan134) n8886_0_0t6
private theorem n8886_0_0j7 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t7
private theorem n8886_0_0j8 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t8
private theorem n8886_0_0j9 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8886_0_0v (by simp) n8886_0_0t9
private theorem n8886_0_0j4 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8886_valid endpointValue8887_valid endpointPass8886_4
private theorem n8886_0_0j10 : SpanFeatureComponent (atomOwner ⟨8886,by decide⟩) 134 (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) (⟨28204237,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8886_valid endpointValue8887_valid endpointPass8886_10
theorem atomReplay8886 : Numerics.SpanFeatureBounds (atomOwner ⟨8886,by decide⟩) (atomSpan ⟨8886,by decide⟩) (atomLeft ⟨8886,by decide⟩) (atomRight ⟨8886,by decide⟩) := by
  have hs : atomSpan ⟨8886,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8886,by decide⟩ = (⟨30460133719,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8886,by decide⟩ = (⟨28204237,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8886_0_0j0
  · exact n8886_0_0j1
  · exact n8886_0_0j2
  · exact n8886_0_0j3
  · exact n8886_0_0j4
  · exact n8886_0_0j5
  · exact n8886_0_0j6
  · exact n8886_0_0j7
  · exact n8886_0_0j8
  · exact n8886_0_0j9
  · exact n8886_0_0j10
private theorem n8887_0_0j0 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t0
private theorem n8887_0_0j1 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t1
private theorem n8887_0_0j2 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t2
private theorem n8887_0_0j3 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t3
private theorem n8887_0_0j5 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t5
private theorem n8887_0_0j6 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8887_0_0v (fun _ => activeSpan134) n8887_0_0t6
private theorem n8887_0_0j7 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t7
private theorem n8887_0_0j8 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t8
private theorem n8887_0_0j9 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8887_0_0v (by simp) n8887_0_0t9
private theorem n8887_0_0j4 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8887_valid endpointValue8888_valid endpointPass8887_4
private theorem n8887_0_0j10 : SpanFeatureComponent (atomOwner ⟨8887,by decide⟩) 134 (⟨28204237,41943040,by decide,by decide⟩ : ℚ) (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8887_valid endpointValue8888_valid endpointPass8887_10
theorem atomReplay8887 : Numerics.SpanFeatureBounds (atomOwner ⟨8887,by decide⟩) (atomSpan ⟨8887,by decide⟩) (atomLeft ⟨8887,by decide⟩) (atomRight ⟨8887,by decide⟩) := by
  have hs : atomSpan ⟨8887,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8887,by decide⟩ = (⟨28204237,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8887,by decide⟩ = (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8887_0_0j0
  · exact n8887_0_0j1
  · exact n8887_0_0j2
  · exact n8887_0_0j3
  · exact n8887_0_0j4
  · exact n8887_0_0j5
  · exact n8887_0_0j6
  · exact n8887_0_0j7
  · exact n8887_0_0j8
  · exact n8887_0_0j9
  · exact n8887_0_0j10
private theorem n8888_0_0j0 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t0
private theorem n8888_0_0j1 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t1
private theorem n8888_0_0j2 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t2
private theorem n8888_0_0j3 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t3
private theorem n8888_0_0j5 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t5
private theorem n8888_0_0j6 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8888_0_0v (fun _ => activeSpan134) n8888_0_0t6
private theorem n8888_0_0j7 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t7
private theorem n8888_0_0j8 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t8
private theorem n8888_0_0j9 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8888_0_0v (by simp) n8888_0_0t9
private theorem n8888_0_0j4 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8888_valid endpointValue8889_valid endpointPass8888_4
private theorem n8888_0_0j10 : SpanFeatureComponent (atomOwner ⟨8888,by decide⟩) 134 (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) (⟨475960321,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8888_valid endpointValue8889_valid endpointPass8888_10
theorem atomReplay8888 : Numerics.SpanFeatureBounds (atomOwner ⟨8888,by decide⟩) (atomSpan ⟨8888,by decide⟩) (atomLeft ⟨8888,by decide⟩) (atomRight ⟨8888,by decide⟩) := by
  have hs : atomSpan ⟨8888,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8888,by decide⟩ = (⟨30461018237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8888,by decide⟩ = (⟨475960321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8888_0_0j0
  · exact n8888_0_0j1
  · exact n8888_0_0j2
  · exact n8888_0_0j3
  · exact n8888_0_0j4
  · exact n8888_0_0j5
  · exact n8888_0_0j6
  · exact n8888_0_0j7
  · exact n8888_0_0j8
  · exact n8888_0_0j9
  · exact n8888_0_0j10
private theorem n8889_0_0j0 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t0
private theorem n8889_0_0j1 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t1
private theorem n8889_0_0j2 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t2
private theorem n8889_0_0j3 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t3
private theorem n8889_0_0j5 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t5
private theorem n8889_0_0j6 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8889_0_0v (fun _ => activeSpan134) n8889_0_0t6
private theorem n8889_0_0j7 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t7
private theorem n8889_0_0j8 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t8
private theorem n8889_0_0j9 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8889_0_0v (by simp) n8889_0_0t9
private theorem n8889_0_0j4 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8889_valid endpointValue8890_valid endpointPass8889_4
private theorem n8889_0_0j10 : SpanFeatureComponent (atomOwner ⟨8889,by decide⟩) 134 (⟨475960321,707788800,by decide,by decide⟩ : ℚ) (⟨45128745,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8889_valid endpointValue8890_valid endpointPass8889_10
theorem atomReplay8889 : Numerics.SpanFeatureBounds (atomOwner ⟨8889,by decide⟩) (atomSpan ⟨8889,by decide⟩) (atomLeft ⟨8889,by decide⟩) (atomRight ⟨8889,by decide⟩) := by
  have hs : atomSpan ⟨8889,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8889,by decide⟩ = (⟨475960321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8889,by decide⟩ = (⟨45128745,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8889_0_0j0
  · exact n8889_0_0j1
  · exact n8889_0_0j2
  · exact n8889_0_0j3
  · exact n8889_0_0j4
  · exact n8889_0_0j5
  · exact n8889_0_0j6
  · exact n8889_0_0j7
  · exact n8889_0_0j8
  · exact n8889_0_0j9
  · exact n8889_0_0j10
private theorem n8890_0_0j0 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t0
private theorem n8890_0_0j1 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t1
private theorem n8890_0_0j2 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t2
private theorem n8890_0_0j3 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t3
private theorem n8890_0_0j5 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t5
private theorem n8890_0_0j6 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8890_0_0v (fun _ => activeSpan134) n8890_0_0t6
private theorem n8890_0_0j7 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t7
private theorem n8890_0_0j8 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t8
private theorem n8890_0_0j9 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8890_0_0v (by simp) n8890_0_0t9
private theorem n8890_0_0j4 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8890_valid endpointValue8891_valid endpointPass8890_4
private theorem n8890_0_0j10 : SpanFeatureComponent (atomOwner ⟨8890,by decide⟩) 134 (⟨45128745,67108864,by decide,by decide⟩ : ℚ) (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8890_valid endpointValue8891_valid endpointPass8890_10
theorem atomReplay8890 : Numerics.SpanFeatureBounds (atomOwner ⟨8890,by decide⟩) (atomSpan ⟨8890,by decide⟩) (atomLeft ⟨8890,by decide⟩) (atomRight ⟨8890,by decide⟩) := by
  have hs : atomSpan ⟨8890,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8890,by decide⟩ = (⟨45128745,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8890,by decide⟩ = (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8890_0_0j0
  · exact n8890_0_0j1
  · exact n8890_0_0j2
  · exact n8890_0_0j3
  · exact n8890_0_0j4
  · exact n8890_0_0j5
  · exact n8890_0_0j6
  · exact n8890_0_0j7
  · exact n8890_0_0j8
  · exact n8890_0_0j9
  · exact n8890_0_0j10
private theorem n8891_0_0j0 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t0
private theorem n8891_0_0j1 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t1
private theorem n8891_0_0j2 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t2
private theorem n8891_0_0j3 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t3
private theorem n8891_0_0j5 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t5
private theorem n8891_0_0j6 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8891_0_0v (fun _ => activeSpan134) n8891_0_0t6
private theorem n8891_0_0j7 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t7
private theorem n8891_0_0j8 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t8
private theorem n8891_0_0j9 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8891_0_0v (by simp) n8891_0_0t9
private theorem n8891_0_0j4 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8891_valid endpointValue8892_valid endpointPass8891_4
private theorem n8891_0_0j10 : SpanFeatureComponent (atomOwner ⟨8891,by decide⟩) 134 (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8891_valid endpointValue8892_valid endpointPass8891_10
theorem atomReplay8891 : Numerics.SpanFeatureBounds (atomOwner ⟨8891,by decide⟩) (atomSpan ⟨8891,by decide⟩) (atomLeft ⟨8891,by decide⟩) (atomRight ⟨8891,by decide⟩) := by
  have hs : atomSpan ⟨8891,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8891,by decide⟩ = (⟨3807793153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8891,by decide⟩ = (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8891_0_0j0
  · exact n8891_0_0j1
  · exact n8891_0_0j2
  · exact n8891_0_0j3
  · exact n8891_0_0j4
  · exact n8891_0_0j5
  · exact n8891_0_0j6
  · exact n8891_0_0j7
  · exact n8891_0_0j8
  · exact n8891_0_0j9
  · exact n8891_0_0j10
private theorem n8892_0_0j0 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t0
private theorem n8892_0_0j1 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t1
private theorem n8892_0_0j2 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t2
private theorem n8892_0_0j3 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t3
private theorem n8892_0_0j5 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t5
private theorem n8892_0_0j6 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8892_0_0v (fun _ => activeSpan134) n8892_0_0t6
private theorem n8892_0_0j7 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t7
private theorem n8892_0_0j8 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t8
private theorem n8892_0_0j9 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8892_0_0v (by simp) n8892_0_0t9
private theorem n8892_0_0j4 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8892_valid endpointValue8893_valid endpointPass8892_4
private theorem n8892_0_0j10 : SpanFeatureComponent (atomOwner ⟨8892,by decide⟩) 134 (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) (⟨269,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8892_valid endpointValue8893_valid endpointPass8892_10
theorem atomReplay8892 : Numerics.SpanFeatureBounds (atomOwner ⟨8892,by decide⟩) (atomSpan ⟨8892,by decide⟩) (atomLeft ⟨8892,by decide⟩) (atomRight ⟨8892,by decide⟩) := by
  have hs : atomSpan ⟨8892,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8892,by decide⟩ = (⟨6092557517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8892,by decide⟩ = (⟨269,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8892_0_0j0
  · exact n8892_0_0j1
  · exact n8892_0_0j2
  · exact n8892_0_0j3
  · exact n8892_0_0j4
  · exact n8892_0_0j5
  · exact n8892_0_0j6
  · exact n8892_0_0j7
  · exact n8892_0_0j8
  · exact n8892_0_0j9
  · exact n8892_0_0j10
private theorem n8893_0_0j0 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t0
private theorem n8893_0_0j1 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t1
private theorem n8893_0_0j2 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t2
private theorem n8893_0_0j3 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t3
private theorem n8893_0_0j5 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t5
private theorem n8893_0_0j6 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8893_0_0v (fun _ => activeSpan134) n8893_0_0t6
private theorem n8893_0_0j7 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t7
private theorem n8893_0_0j8 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t8
private theorem n8893_0_0j9 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8893_0_0v (by simp) n8893_0_0t9
private theorem n8893_0_0j4 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8893_valid endpointValue8894_valid endpointPass8893_4
private theorem n8893_0_0j10 : SpanFeatureComponent (atomOwner ⟨8893,by decide⟩) 134 (⟨269,400,by decide,by decide⟩ : ℚ) (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8893_valid endpointValue8894_valid endpointPass8893_10
theorem atomReplay8893 : Numerics.SpanFeatureBounds (atomOwner ⟨8893,by decide⟩) (atomSpan ⟨8893,by decide⟩) (atomLeft ⟨8893,by decide⟩) (atomRight ⟨8893,by decide⟩) := by
  have hs : atomSpan ⟨8893,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8893,by decide⟩ = (⟨269,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8893,by decide⟩ = (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8893_0_0j0
  · exact n8893_0_0j1
  · exact n8893_0_0j2
  · exact n8893_0_0j3
  · exact n8893_0_0j4
  · exact n8893_0_0j5
  · exact n8893_0_0j6
  · exact n8893_0_0j7
  · exact n8893_0_0j8
  · exact n8893_0_0j9
  · exact n8893_0_0j10
private theorem n8894_0_0j0 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t0
private theorem n8894_0_0j1 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t1
private theorem n8894_0_0j2 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t2
private theorem n8894_0_0j3 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t3
private theorem n8894_0_0j5 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t5
private theorem n8894_0_0j6 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8894_0_0v (fun _ => activeSpan134) n8894_0_0t6
private theorem n8894_0_0j7 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t7
private theorem n8894_0_0j8 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t8
private theorem n8894_0_0j9 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8894_0_0v (by simp) n8894_0_0t9
private theorem n8894_0_0j4 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8894_valid endpointValue8895_valid endpointPass8894_4
private theorem n8894_0_0j10 : SpanFeatureComponent (atomOwner ⟨8894,by decide⟩) 134 (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8894_valid endpointValue8895_valid endpointPass8894_10
theorem atomReplay8894 : Numerics.SpanFeatureBounds (atomOwner ⟨8894,by decide⟩) (atomSpan ⟨8894,by decide⟩) (atomLeft ⟨8894,by decide⟩) (atomRight ⟨8894,by decide⟩) := by
  have hs : atomSpan ⟨8894,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8894,by decide⟩ = (⟨30463672319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8894,by decide⟩ = (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8894_0_0j0
  · exact n8894_0_0j1
  · exact n8894_0_0j2
  · exact n8894_0_0j3
  · exact n8894_0_0j4
  · exact n8894_0_0j5
  · exact n8894_0_0j6
  · exact n8894_0_0j7
  · exact n8894_0_0j8
  · exact n8894_0_0j9
  · exact n8894_0_0j10
private theorem n8895_0_0j0 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t0
private theorem n8895_0_0j1 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t1
private theorem n8895_0_0j2 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t2
private theorem n8895_0_0j3 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t3
private theorem n8895_0_0j5 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t5
private theorem n8895_0_0j6 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8895_0_0v (fun _ => activeSpan134) n8895_0_0t6
private theorem n8895_0_0j7 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t7
private theorem n8895_0_0j8 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t8
private theorem n8895_0_0j9 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8895_0_0v (by simp) n8895_0_0t9
private theorem n8895_0_0j4 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8895_valid endpointValue8896_valid endpointPass8895_4
private theorem n8895_0_0j10 : SpanFeatureComponent (atomOwner ⟨8895,by decide⟩) 134 (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8895_valid endpointValue8896_valid endpointPass8895_10
theorem atomReplay8895 : Numerics.SpanFeatureBounds (atomOwner ⟨8895,by decide⟩) (atomSpan ⟨8895,by decide⟩) (atomLeft ⟨8895,by decide⟩) (atomRight ⟨8895,by decide⟩) := by
  have hs : atomSpan ⟨8895,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8895,by decide⟩ = (⟨761602867,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8895,by decide⟩ = (⟨1128316927,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8895_0_0j0
  · exact n8895_0_0j1
  · exact n8895_0_0j2
  · exact n8895_0_0j3
  · exact n8895_0_0j4
  · exact n8895_0_0j5
  · exact n8895_0_0j6
  · exact n8895_0_0j7
  · exact n8895_0_0j8
  · exact n8895_0_0j9
  · exact n8895_0_0j10

theorem replayPart277 : CoversIndices AtomReplayed 8864 8896 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8864 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8864
  · intro h
    exact atomReplay8865
  · intro h
    exact atomReplay8866
  · intro h
    exact atomReplay8867
  · intro h
    exact atomReplay8868
  · intro h
    exact atomReplay8869
  · intro h
    exact atomReplay8870
  · intro h
    exact atomReplay8871
  · intro h
    exact atomReplay8872
  · intro h
    exact atomReplay8873
  · intro h
    exact atomReplay8874
  · intro h
    exact atomReplay8875
  · intro h
    exact atomReplay8876
  · intro h
    exact atomReplay8877
  · intro h
    exact atomReplay8878
  · intro h
    exact atomReplay8879
  · intro h
    exact atomReplay8880
  · intro h
    exact atomReplay8881
  · intro h
    exact atomReplay8882
  · intro h
    exact atomReplay8883
  · intro h
    exact atomReplay8884
  · intro h
    exact atomReplay8885
  · intro h
    exact atomReplay8886
  · intro h
    exact atomReplay8887
  · intro h
    exact atomReplay8888
  · intro h
    exact atomReplay8889
  · intro h
    exact atomReplay8890
  · intro h
    exact atomReplay8891
  · intro h
    exact atomReplay8892
  · intro h
    exact atomReplay8893
  · intro h
    exact atomReplay8894
  · intro h
    exact atomReplay8895
end Frankl.CertificateFeature
