import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part152
import Frankl.CertificateFeatureReplay.Part150
import Frankl.CertificateActiveSets.Part031
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4864_0_0j0 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t0
private theorem n4864_0_0j1 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t1
private theorem n4864_0_0j2 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t2
private theorem n4864_0_0j3 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t3
private theorem n4864_0_0j5 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t5
private theorem n4864_0_0j6 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4864_0_0v (fun _ => activeSpan127) n4864_0_0t6
private theorem n4864_0_0j7 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t7
private theorem n4864_0_0j8 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t8
private theorem n4864_0_0j9 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4864_0_0v (by simp) n4864_0_0t9
private theorem n4864_0_0j4 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4864_valid endpointValue4865_valid endpointPass4864_4
private theorem n4864_0_0j10 : SpanFeatureComponent (atomOwner ⟨4864,by decide⟩) 127 (⟨7076213,11059200,by decide,by decide⟩ : ℚ) (⟨134187477,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4864_valid endpointValue4865_valid endpointPass4864_10
theorem atomReplay4864 : Numerics.SpanFeatureBounds (atomOwner ⟨4864,by decide⟩) (atomSpan ⟨4864,by decide⟩) (atomLeft ⟨4864,by decide⟩) (atomRight ⟨4864,by decide⟩) := by
  have hs : atomSpan ⟨4864,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4864,by decide⟩ = (⟨7076213,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4864,by decide⟩ = (⟨134187477,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4864_0_0j0
  · exact n4864_0_0j1
  · exact n4864_0_0j2
  · exact n4864_0_0j3
  · exact n4864_0_0j4
  · exact n4864_0_0j5
  · exact n4864_0_0j6
  · exact n4864_0_0j7
  · exact n4864_0_0j8
  · exact n4864_0_0j9
  · exact n4864_0_0j10
private theorem n4865_0_0j0 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t0
private theorem n4865_0_0j1 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t1
private theorem n4865_0_0j2 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t2
private theorem n4865_0_0j3 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t3
private theorem n4865_0_0j5 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t5
private theorem n4865_0_0j6 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4865_0_0v (fun _ => activeSpan127) n4865_0_0t6
private theorem n4865_0_0j7 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t7
private theorem n4865_0_0j8 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t8
private theorem n4865_0_0j9 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4865_0_0v (by simp) n4865_0_0t9
private theorem n4865_0_0j4 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4865_valid endpointValue4866_valid endpointPass4865_4
private theorem n4865_0_0j10 : SpanFeatureComponent (atomOwner ⟨4865,by decide⟩) 127 (⟨134187477,209715200,by decide,by decide⟩ : ℚ) (⟨452887723,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4865_valid endpointValue4866_valid endpointPass4865_10
theorem atomReplay4865 : Numerics.SpanFeatureBounds (atomOwner ⟨4865,by decide⟩) (atomSpan ⟨4865,by decide⟩) (atomLeft ⟨4865,by decide⟩) (atomRight ⟨4865,by decide⟩) := by
  have hs : atomSpan ⟨4865,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4865,by decide⟩ = (⟨134187477,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4865,by decide⟩ = (⟨452887723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4865_0_0j0
  · exact n4865_0_0j1
  · exact n4865_0_0j2
  · exact n4865_0_0j3
  · exact n4865_0_0j4
  · exact n4865_0_0j5
  · exact n4865_0_0j6
  · exact n4865_0_0j7
  · exact n4865_0_0j8
  · exact n4865_0_0j9
  · exact n4865_0_0j10
private theorem n4866_0_0j0 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t0
private theorem n4866_0_0j1 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t1
private theorem n4866_0_0j2 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t2
private theorem n4866_0_0j3 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t3
private theorem n4866_0_0j5 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t5
private theorem n4866_0_0j6 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4866_0_0v (fun _ => activeSpan127) n4866_0_0t6
private theorem n4866_0_0j7 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t7
private theorem n4866_0_0j8 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t8
private theorem n4866_0_0j9 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4866_0_0v (by simp) n4866_0_0t9
private theorem n4866_0_0j4 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4866_valid endpointValue4867_valid endpointPass4866_4
private theorem n4866_0_0j10 : SpanFeatureComponent (atomOwner ⟨4866,by decide⟩) 127 (⟨452887723,707788800,by decide,by decide⟩ : ℚ) (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4866_valid endpointValue4867_valid endpointPass4866_10
theorem atomReplay4866 : Numerics.SpanFeatureBounds (atomOwner ⟨4866,by decide⟩) (atomSpan ⟨4866,by decide⟩) (atomLeft ⟨4866,by decide⟩) (atomRight ⟨4866,by decide⟩) := by
  have hs : atomSpan ⟨4866,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4866,by decide⟩ = (⟨452887723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4866,by decide⟩ = (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4866_0_0j0
  · exact n4866_0_0j1
  · exact n4866_0_0j2
  · exact n4866_0_0j3
  · exact n4866_0_0j4
  · exact n4866_0_0j5
  · exact n4866_0_0j6
  · exact n4866_0_0j7
  · exact n4866_0_0j8
  · exact n4866_0_0j9
  · exact n4866_0_0j10
private theorem n4867_0_0j0 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t0
private theorem n4867_0_0j1 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t1
private theorem n4867_0_0j2 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t2
private theorem n4867_0_0j3 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t3
private theorem n4867_0_0j5 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t5
private theorem n4867_0_0j6 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4867_0_0v (fun _ => activeSpan127) n4867_0_0t6
private theorem n4867_0_0j7 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t7
private theorem n4867_0_0j8 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t8
private theorem n4867_0_0j9 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4867_0_0v (by simp) n4867_0_0t9
private theorem n4867_0_0j4 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4867_valid endpointValue4868_valid endpointPass4867_4
private theorem n4867_0_0j10 : SpanFeatureComponent (atomOwner ⟨4867,by decide⟩) 127 (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) (⟨2096747,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4867_valid endpointValue4868_valid endpointPass4867_10
theorem atomReplay4867 : Numerics.SpanFeatureBounds (atomOwner ⟨4867,by decide⟩) (atomSpan ⟨4867,by decide⟩) (atomLeft ⟨4867,by decide⟩) (atomRight ⟨4867,by decide⟩) := by
  have hs : atomSpan ⟨4867,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4867,by decide⟩ = (⟨724628153,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4867,by decide⟩ = (⟨2096747,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4867_0_0j0
  · exact n4867_0_0j1
  · exact n4867_0_0j2
  · exact n4867_0_0j3
  · exact n4867_0_0j4
  · exact n4867_0_0j5
  · exact n4867_0_0j6
  · exact n4867_0_0j7
  · exact n4867_0_0j8
  · exact n4867_0_0j9
  · exact n4867_0_0j10
private theorem n4868_0_0j0 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t0
private theorem n4868_0_0j1 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t1
private theorem n4868_0_0j2 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t2
private theorem n4868_0_0j3 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t3
private theorem n4868_0_0j5 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t5
private theorem n4868_0_0j6 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4868_0_0v (fun _ => activeSpan127) n4868_0_0t6
private theorem n4868_0_0j7 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t7
private theorem n4868_0_0j8 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t8
private theorem n4868_0_0j9 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4868_0_0v (by simp) n4868_0_0t9
private theorem n4868_0_0j4 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4868_valid endpointValue4869_valid endpointPass4868_4
private theorem n4868_0_0j10 : SpanFeatureComponent (atomOwner ⟨4868,by decide⟩) 127 (⟨2096747,3276800,by decide,by decide⟩ : ℚ) (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4868_valid endpointValue4869_valid endpointPass4868_10
theorem atomReplay4868 : Numerics.SpanFeatureBounds (atomOwner ⟨4868,by decide⟩) (atomSpan ⟨4868,by decide⟩) (atomLeft ⟨4868,by decide⟩) (atomRight ⟨4868,by decide⟩) := by
  have hs : atomSpan ⟨4868,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4868,by decide⟩ = (⟨2096747,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4868,by decide⟩ = (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4868_0_0j0
  · exact n4868_0_0j1
  · exact n4868_0_0j2
  · exact n4868_0_0j3
  · exact n4868_0_0j4
  · exact n4868_0_0j5
  · exact n4868_0_0j6
  · exact n4868_0_0j7
  · exact n4868_0_0j8
  · exact n4868_0_0j9
  · exact n4868_0_0j10
private theorem n4869_0_0j0 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t0
private theorem n4869_0_0j1 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t1
private theorem n4869_0_0j2 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t2
private theorem n4869_0_0j3 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t3
private theorem n4869_0_0j5 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t5
private theorem n4869_0_0j6 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4869_0_0v (fun _ => activeSpan127) n4869_0_0t6
private theorem n4869_0_0j7 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t7
private theorem n4869_0_0j8 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t8
private theorem n4869_0_0j9 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4869_0_0v (by simp) n4869_0_0t9
private theorem n4869_0_0j4 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4869_valid endpointValue4870_valid endpointPass4869_4
private theorem n4869_0_0j10 : SpanFeatureComponent (atomOwner ⟨4869,by decide⟩) 127 (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) (⟨452906513,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4869_valid endpointValue4870_valid endpointPass4869_10
theorem atomReplay4869 : Numerics.SpanFeatureBounds (atomOwner ⟨4869,by decide⟩) (atomSpan ⟨4869,by decide⟩) (atomLeft ⟨4869,by decide⟩) (atomRight ⟨4869,by decide⟩) := by
  have hs : atomSpan ⟨4869,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4869,by decide⟩ = (⟨3623215931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4869,by decide⟩ = (⟨452906513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4869_0_0j0
  · exact n4869_0_0j1
  · exact n4869_0_0j2
  · exact n4869_0_0j3
  · exact n4869_0_0j4
  · exact n4869_0_0j5
  · exact n4869_0_0j6
  · exact n4869_0_0j7
  · exact n4869_0_0j8
  · exact n4869_0_0j9
  · exact n4869_0_0j10
private theorem n4870_0_0j0 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t0
private theorem n4870_0_0j1 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t1
private theorem n4870_0_0j2 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t2
private theorem n4870_0_0j3 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t3
private theorem n4870_0_0j5 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t5
private theorem n4870_0_0j6 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4870_0_0v (fun _ => activeSpan127) n4870_0_0t6
private theorem n4870_0_0j7 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t7
private theorem n4870_0_0j8 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t8
private theorem n4870_0_0j9 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4870_0_0v (by simp) n4870_0_0t9
private theorem n4870_0_0j4 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4870_valid endpointValue4871_valid endpointPass4870_4
private theorem n4870_0_0j10 : SpanFeatureComponent (atomOwner ⟨4870,by decide⟩) 127 (⟨452906513,707788800,by decide,by decide⟩ : ℚ) (⟨134195827,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4870_valid endpointValue4871_valid endpointPass4870_10
theorem atomReplay4870 : Numerics.SpanFeatureBounds (atomOwner ⟨4870,by decide⟩) (atomSpan ⟨4870,by decide⟩) (atomLeft ⟨4870,by decide⟩) (atomRight ⟨4870,by decide⟩) := by
  have hs : atomSpan ⟨4870,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4870,by decide⟩ = (⟨452906513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4870,by decide⟩ = (⟨134195827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4870_0_0j0
  · exact n4870_0_0j1
  · exact n4870_0_0j2
  · exact n4870_0_0j3
  · exact n4870_0_0j4
  · exact n4870_0_0j5
  · exact n4870_0_0j6
  · exact n4870_0_0j7
  · exact n4870_0_0j8
  · exact n4870_0_0j9
  · exact n4870_0_0j10
private theorem n4871_0_0j0 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t0
private theorem n4871_0_0j1 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t1
private theorem n4871_0_0j2 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t2
private theorem n4871_0_0j3 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t3
private theorem n4871_0_0j5 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t5
private theorem n4871_0_0j6 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4871_0_0v (fun _ => activeSpan127) n4871_0_0t6
private theorem n4871_0_0j7 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t7
private theorem n4871_0_0j8 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t8
private theorem n4871_0_0j9 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4871_0_0v (by simp) n4871_0_0t9
private theorem n4871_0_0j4 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4871_valid endpointValue4872_valid endpointPass4871_4
private theorem n4871_0_0j10 : SpanFeatureComponent (atomOwner ⟨4871,by decide⟩) 127 (⟨134195827,209715200,by decide,by decide⟩ : ℚ) (⟨4423,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4871_valid endpointValue4872_valid endpointPass4871_10
theorem atomReplay4871 : Numerics.SpanFeatureBounds (atomOwner ⟨4871,by decide⟩) (atomSpan ⟨4871,by decide⟩) (atomLeft ⟨4871,by decide⟩) (atomRight ⟨4871,by decide⟩) := by
  have hs : atomSpan ⟨4871,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4871,by decide⟩ = (⟨134195827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4871,by decide⟩ = (⟨4423,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4871_0_0j0
  · exact n4871_0_0j1
  · exact n4871_0_0j2
  · exact n4871_0_0j3
  · exact n4871_0_0j4
  · exact n4871_0_0j5
  · exact n4871_0_0j6
  · exact n4871_0_0j7
  · exact n4871_0_0j8
  · exact n4871_0_0j9
  · exact n4871_0_0j10
private theorem n4872_0_0j0 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t0
private theorem n4872_0_0j1 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t1
private theorem n4872_0_0j2 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t2
private theorem n4872_0_0j3 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t3
private theorem n4872_0_0j5 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t5
private theorem n4872_0_0j6 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4872_0_0v (fun _ => activeSpan127) n4872_0_0t6
private theorem n4872_0_0j7 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t7
private theorem n4872_0_0j8 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t8
private theorem n4872_0_0j9 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4872_0_0v (by simp) n4872_0_0t9
private theorem n4872_0_0j4 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4872_valid endpointValue4873_valid endpointPass4872_4
private theorem n4872_0_0j10 : SpanFeatureComponent (atomOwner ⟨4872,by decide⟩) 127 (⟨4423,6912,by decide,by decide⟩ : ℚ) (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4872_valid endpointValue4873_valid endpointPass4872_10
theorem atomReplay4872 : Numerics.SpanFeatureBounds (atomOwner ⟨4872,by decide⟩) (atomSpan ⟨4872,by decide⟩) (atomLeft ⟨4872,by decide⟩) (atomRight ⟨4872,by decide⟩) := by
  have hs : atomSpan ⟨4872,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4872,by decide⟩ = (⟨4423,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4872,by decide⟩ = (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4872_0_0j0
  · exact n4872_0_0j1
  · exact n4872_0_0j2
  · exact n4872_0_0j3
  · exact n4872_0_0j4
  · exact n4872_0_0j5
  · exact n4872_0_0j6
  · exact n4872_0_0j7
  · exact n4872_0_0j8
  · exact n4872_0_0j9
  · exact n4872_0_0j10
private theorem n4873_0_0j0 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t0
private theorem n4873_0_0j1 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t1
private theorem n4873_0_0j2 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t2
private theorem n4873_0_0j3 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t3
private theorem n4873_0_0j5 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t5
private theorem n4873_0_0j6 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4873_0_0v (fun _ => activeSpan127) n4873_0_0t6
private theorem n4873_0_0j7 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t7
private theorem n4873_0_0j8 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t8
private theorem n4873_0_0j9 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4873_0_0v (by simp) n4873_0_0t9
private theorem n4873_0_0j4 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4873_valid endpointValue4874_valid endpointPass4873_4
private theorem n4873_0_0j10 : SpanFeatureComponent (atomOwner ⟨4873,by decide⟩) 127 (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) (⟨16774941,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4873_valid endpointValue4874_valid endpointPass4873_10
theorem atomReplay4873 : Numerics.SpanFeatureBounds (atomOwner ⟨4873,by decide⟩) (atomSpan ⟨4873,by decide⟩) (atomLeft ⟨4873,by decide⟩) (atomRight ⟨4873,by decide⟩) := by
  have hs : atomSpan ⟨4873,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4873,by decide⟩ = (⟨3623354911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4873,by decide⟩ = (⟨16774941,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4873_0_0j0
  · exact n4873_0_0j1
  · exact n4873_0_0j2
  · exact n4873_0_0j3
  · exact n4873_0_0j4
  · exact n4873_0_0j5
  · exact n4873_0_0j6
  · exact n4873_0_0j7
  · exact n4873_0_0j8
  · exact n4873_0_0j9
  · exact n4873_0_0j10
private theorem n4874_0_0j0 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t0
private theorem n4874_0_0j1 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t1
private theorem n4874_0_0j2 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t2
private theorem n4874_0_0j3 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t3
private theorem n4874_0_0j5 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t5
private theorem n4874_0_0j6 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4874_0_0v (fun _ => activeSpan127) n4874_0_0t6
private theorem n4874_0_0j7 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t7
private theorem n4874_0_0j8 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t8
private theorem n4874_0_0j9 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4874_0_0v (by simp) n4874_0_0t9
private theorem n4874_0_0j4 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4874_valid endpointValue4875_valid endpointPass4874_4
private theorem n4874_0_0j10 : SpanFeatureComponent (atomOwner ⟨4874,by decide⟩) 127 (⟨16774941,26214400,by decide,by decide⟩ : ℚ) (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4874_valid endpointValue4875_valid endpointPass4874_10
theorem atomReplay4874 : Numerics.SpanFeatureBounds (atomOwner ⟨4874,by decide⟩) (atomSpan ⟨4874,by decide⟩) (atomLeft ⟨4874,by decide⟩) (atomRight ⟨4874,by decide⟩) := by
  have hs : atomSpan ⟨4874,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4874,by decide⟩ = (⟨16774941,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4874,by decide⟩ = (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4874_0_0j0
  · exact n4874_0_0j1
  · exact n4874_0_0j2
  · exact n4874_0_0j3
  · exact n4874_0_0j4
  · exact n4874_0_0j5
  · exact n4874_0_0j6
  · exact n4874_0_0j7
  · exact n4874_0_0j8
  · exact n4874_0_0j9
  · exact n4874_0_0j10
private theorem n4875_0_0j0 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t0
private theorem n4875_0_0j1 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t1
private theorem n4875_0_0j2 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t2
private theorem n4875_0_0j3 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t3
private theorem n4875_0_0j5 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t5
private theorem n4875_0_0j6 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4875_0_0v (fun _ => activeSpan127) n4875_0_0t6
private theorem n4875_0_0j7 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t7
private theorem n4875_0_0j8 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t8
private theorem n4875_0_0j9 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4875_0_0v (by simp) n4875_0_0t9
private theorem n4875_0_0j4 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4875_valid endpointValue4876_valid endpointPass4875_4
private theorem n4875_0_0j10 : SpanFeatureComponent (atomOwner ⟨4875,by decide⟩) 127 (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) (⟨56616391,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4875_valid endpointValue4876_valid endpointPass4875_10
theorem atomReplay4875 : Numerics.SpanFeatureBounds (atomOwner ⟨4875,by decide⟩) (atomSpan ⟨4875,by decide⟩) (atomLeft ⟨4875,by decide⟩) (atomRight ⟨4875,by decide⟩) := by
  have hs : atomSpan ⟨4875,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4875,by decide⟩ = (⟨3623418629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4875,by decide⟩ = (⟨56616391,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4875_0_0j0
  · exact n4875_0_0j1
  · exact n4875_0_0j2
  · exact n4875_0_0j3
  · exact n4875_0_0j4
  · exact n4875_0_0j5
  · exact n4875_0_0j6
  · exact n4875_0_0j7
  · exact n4875_0_0j8
  · exact n4875_0_0j9
  · exact n4875_0_0j10
private theorem n4876_0_0j0 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t0
private theorem n4876_0_0j1 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t1
private theorem n4876_0_0j2 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t2
private theorem n4876_0_0j3 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t3
private theorem n4876_0_0j5 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t5
private theorem n4876_0_0j6 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4876_0_0v (fun _ => activeSpan127) n4876_0_0t6
private theorem n4876_0_0j7 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t7
private theorem n4876_0_0j8 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t8
private theorem n4876_0_0j9 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4876_0_0v (by simp) n4876_0_0t9
private theorem n4876_0_0j4 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4876_valid endpointValue4877_valid endpointPass4876_4
private theorem n4876_0_0j10 : SpanFeatureComponent (atomOwner ⟨4876,by decide⟩) 127 (⟨56616391,88473600,by decide,by decide⟩ : ℚ) (⟨452938357,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4876_valid endpointValue4877_valid endpointPass4876_10
theorem atomReplay4876 : Numerics.SpanFeatureBounds (atomOwner ⟨4876,by decide⟩) (atomSpan ⟨4876,by decide⟩) (atomLeft ⟨4876,by decide⟩) (atomRight ⟨4876,by decide⟩) := by
  have hs : atomSpan ⟨4876,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4876,by decide⟩ = (⟨56616391,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4876,by decide⟩ = (⟨452938357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4876_0_0j0
  · exact n4876_0_0j1
  · exact n4876_0_0j2
  · exact n4876_0_0j3
  · exact n4876_0_0j4
  · exact n4876_0_0j5
  · exact n4876_0_0j6
  · exact n4876_0_0j7
  · exact n4876_0_0j8
  · exact n4876_0_0j9
  · exact n4876_0_0j10
private theorem n4877_0_0j0 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t0
private theorem n4877_0_0j1 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t1
private theorem n4877_0_0j2 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t2
private theorem n4877_0_0j3 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t3
private theorem n4877_0_0j5 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t5
private theorem n4877_0_0j6 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4877_0_0v (fun _ => activeSpan127) n4877_0_0t6
private theorem n4877_0_0j7 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t7
private theorem n4877_0_0j8 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t8
private theorem n4877_0_0j9 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4877_0_0v (by simp) n4877_0_0t9
private theorem n4877_0_0j4 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4877_valid endpointValue4878_valid endpointPass4877_4
private theorem n4877_0_0j10 : SpanFeatureComponent (atomOwner ⟨4877,by decide⟩) 127 (⟨452938357,707788800,by decide,by decide⟩ : ℚ) (⟨262121,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4877_valid endpointValue4878_valid endpointPass4877_10
theorem atomReplay4877 : Numerics.SpanFeatureBounds (atomOwner ⟨4877,by decide⟩) (atomSpan ⟨4877,by decide⟩) (atomLeft ⟨4877,by decide⟩) (atomRight ⟨4877,by decide⟩) := by
  have hs : atomSpan ⟨4877,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4877,by decide⟩ = (⟨452938357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4877,by decide⟩ = (⟨262121,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4877_0_0j0
  · exact n4877_0_0j1
  · exact n4877_0_0j2
  · exact n4877_0_0j3
  · exact n4877_0_0j4
  · exact n4877_0_0j5
  · exact n4877_0_0j6
  · exact n4877_0_0j7
  · exact n4877_0_0j8
  · exact n4877_0_0j9
  · exact n4877_0_0j10
private theorem n4878_0_0j0 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t0
private theorem n4878_0_0j1 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t1
private theorem n4878_0_0j2 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t2
private theorem n4878_0_0j3 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t3
private theorem n4878_0_0j5 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t5
private theorem n4878_0_0j6 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4878_0_0v (fun _ => activeSpan127) n4878_0_0t6
private theorem n4878_0_0j7 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t7
private theorem n4878_0_0j8 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t8
private theorem n4878_0_0j9 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4878_0_0v (by simp) n4878_0_0t9
private theorem n4878_0_0j4 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4878_valid endpointValue4879_valid endpointPass4878_4
private theorem n4878_0_0j10 : SpanFeatureComponent (atomOwner ⟨4878,by decide⟩) 127 (⟨262121,409600,by decide,by decide⟩ : ℚ) (⟨90590263,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4878_valid endpointValue4879_valid endpointPass4878_10
theorem atomReplay4878 : Numerics.SpanFeatureBounds (atomOwner ⟨4878,by decide⟩) (atomSpan ⟨4878,by decide⟩) (atomLeft ⟨4878,by decide⟩) (atomRight ⟨4878,by decide⟩) := by
  have hs : atomSpan ⟨4878,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4878,by decide⟩ = (⟨262121,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4878,by decide⟩ = (⟨90590263,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4878_0_0j0
  · exact n4878_0_0j1
  · exact n4878_0_0j2
  · exact n4878_0_0j3
  · exact n4878_0_0j4
  · exact n4878_0_0j5
  · exact n4878_0_0j6
  · exact n4878_0_0j7
  · exact n4878_0_0j8
  · exact n4878_0_0j9
  · exact n4878_0_0j10
private theorem n4879_0_0j0 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t0
private theorem n4879_0_0j1 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t1
private theorem n4879_0_0j2 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t2
private theorem n4879_0_0j3 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t3
private theorem n4879_0_0j5 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t5
private theorem n4879_0_0j6 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4879_0_0v (fun _ => activeSpan127) n4879_0_0t6
private theorem n4879_0_0j7 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t7
private theorem n4879_0_0j8 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t8
private theorem n4879_0_0j9 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4879_0_0v (by simp) n4879_0_0t9
private theorem n4879_0_0j4 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4879_valid endpointValue4880_valid endpointPass4879_4
private theorem n4879_0_0j10 : SpanFeatureComponent (atomOwner ⟨4879,by decide⟩) 127 (⟨90590263,141557760,by decide,by decide⟩ : ℚ) (⟨56619629,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4879_valid endpointValue4880_valid endpointPass4879_10
theorem atomReplay4879 : Numerics.SpanFeatureBounds (atomOwner ⟨4879,by decide⟩) (atomSpan ⟨4879,by decide⟩) (atomLeft ⟨4879,by decide⟩) (atomRight ⟨4879,by decide⟩) := by
  have hs : atomSpan ⟨4879,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4879,by decide⟩ = (⟨90590263,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4879,by decide⟩ = (⟨56619629,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4879_0_0j0
  · exact n4879_0_0j1
  · exact n4879_0_0j2
  · exact n4879_0_0j3
  · exact n4879_0_0j4
  · exact n4879_0_0j5
  · exact n4879_0_0j6
  · exact n4879_0_0j7
  · exact n4879_0_0j8
  · exact n4879_0_0j9
  · exact n4879_0_0j10
private theorem n4880_0_0j0 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t0
private theorem n4880_0_0j1 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t1
private theorem n4880_0_0j2 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t2
private theorem n4880_0_0j3 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t3
private theorem n4880_0_0j5 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t5
private theorem n4880_0_0j6 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4880_0_0v (fun _ => activeSpan127) n4880_0_0t6
private theorem n4880_0_0j7 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t7
private theorem n4880_0_0j8 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t8
private theorem n4880_0_0j9 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4880_0_0v (by simp) n4880_0_0t9
private theorem n4880_0_0j4 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4880_valid endpointValue4881_valid endpointPass4880_4
private theorem n4880_0_0j10 : SpanFeatureComponent (atomOwner ⟨4880,by decide⟩) 127 (⟨56619629,88473600,by decide,by decide⟩ : ℚ) (⟨16776379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4880_valid endpointValue4881_valid endpointPass4880_10
theorem atomReplay4880 : Numerics.SpanFeatureBounds (atomOwner ⟨4880,by decide⟩) (atomSpan ⟨4880,by decide⟩) (atomLeft ⟨4880,by decide⟩) (atomRight ⟨4880,by decide⟩) := by
  have hs : atomSpan ⟨4880,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4880,by decide⟩ = (⟨56619629,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4880,by decide⟩ = (⟨16776379,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4880_0_0j0
  · exact n4880_0_0j1
  · exact n4880_0_0j2
  · exact n4880_0_0j3
  · exact n4880_0_0j4
  · exact n4880_0_0j5
  · exact n4880_0_0j6
  · exact n4880_0_0j7
  · exact n4880_0_0j8
  · exact n4880_0_0j9
  · exact n4880_0_0j10
private theorem n4881_0_0j0 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t0
private theorem n4881_0_0j1 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t1
private theorem n4881_0_0j2 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t2
private theorem n4881_0_0j3 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t3
private theorem n4881_0_0j5 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t5
private theorem n4881_0_0j6 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4881_0_0v (fun _ => activeSpan127) n4881_0_0t6
private theorem n4881_0_0j7 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t7
private theorem n4881_0_0j8 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t8
private theorem n4881_0_0j9 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4881_0_0v (by simp) n4881_0_0t9
private theorem n4881_0_0j4 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4881_valid endpointValue4882_valid endpointPass4881_4
private theorem n4881_0_0j10 : SpanFeatureComponent (atomOwner ⟨4881,by decide⟩) 127 (⟨16776379,26214400,by decide,by decide⟩ : ℚ) (⟨884701,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4881_valid endpointValue4882_valid endpointPass4881_10
theorem atomReplay4881 : Numerics.SpanFeatureBounds (atomOwner ⟨4881,by decide⟩) (atomSpan ⟨4881,by decide⟩) (atomLeft ⟨4881,by decide⟩) (atomRight ⟨4881,by decide⟩) := by
  have hs : atomSpan ⟨4881,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4881,by decide⟩ = (⟨16776379,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4881,by decide⟩ = (⟨884701,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4881_0_0j0
  · exact n4881_0_0j1
  · exact n4881_0_0j2
  · exact n4881_0_0j3
  · exact n4881_0_0j4
  · exact n4881_0_0j5
  · exact n4881_0_0j6
  · exact n4881_0_0j7
  · exact n4881_0_0j8
  · exact n4881_0_0j9
  · exact n4881_0_0j10
private theorem n4882_0_0j0 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t0
private theorem n4882_0_0j1 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t1
private theorem n4882_0_0j2 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t2
private theorem n4882_0_0j3 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t3
private theorem n4882_0_0j5 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t5
private theorem n4882_0_0j6 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4882_0_0v (fun _ => activeSpan127) n4882_0_0t6
private theorem n4882_0_0j7 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t7
private theorem n4882_0_0j8 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t8
private theorem n4882_0_0j9 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4882_0_0v (by simp) n4882_0_0t9
private theorem n4882_0_0j4 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4882_valid endpointValue4883_valid endpointPass4882_4
private theorem n4882_0_0j10 : SpanFeatureComponent (atomOwner ⟨4882,by decide⟩) 127 (⟨884701,1382400,by decide,by decide⟩ : ℚ) (⟨419421,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4882_valid endpointValue4883_valid endpointPass4882_10
theorem atomReplay4882 : Numerics.SpanFeatureBounds (atomOwner ⟨4882,by decide⟩) (atomSpan ⟨4882,by decide⟩) (atomLeft ⟨4882,by decide⟩) (atomRight ⟨4882,by decide⟩) := by
  have hs : atomSpan ⟨4882,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4882,by decide⟩ = (⟨884701,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4882,by decide⟩ = (⟨419421,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4882_0_0j0
  · exact n4882_0_0j1
  · exact n4882_0_0j2
  · exact n4882_0_0j3
  · exact n4882_0_0j4
  · exact n4882_0_0j5
  · exact n4882_0_0j6
  · exact n4882_0_0j7
  · exact n4882_0_0j8
  · exact n4882_0_0j9
  · exact n4882_0_0j10
private theorem n4883_0_0j0 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t0
private theorem n4883_0_0j1 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t1
private theorem n4883_0_0j2 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t2
private theorem n4883_0_0j3 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t3
private theorem n4883_0_0j5 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t5
private theorem n4883_0_0j6 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4883_0_0v (fun _ => activeSpan127) n4883_0_0t6
private theorem n4883_0_0j7 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t7
private theorem n4883_0_0j8 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t8
private theorem n4883_0_0j9 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4883_0_0v (by simp) n4883_0_0t9
private theorem n4883_0_0j4 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4883_valid endpointValue4884_valid endpointPass4883_4
private theorem n4883_0_0j10 : SpanFeatureComponent (atomOwner ⟨4883,by decide⟩) 127 (⟨419421,655360,by decide,by decide⟩ : ℚ) (⟨7077817,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4883_valid endpointValue4884_valid endpointPass4883_10
theorem atomReplay4883 : Numerics.SpanFeatureBounds (atomOwner ⟨4883,by decide⟩) (atomSpan ⟨4883,by decide⟩) (atomLeft ⟨4883,by decide⟩) (atomRight ⟨4883,by decide⟩) := by
  have hs : atomSpan ⟨4883,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4883,by decide⟩ = (⟨419421,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4883,by decide⟩ = (⟨7077817,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4883_0_0j0
  · exact n4883_0_0j1
  · exact n4883_0_0j2
  · exact n4883_0_0j3
  · exact n4883_0_0j4
  · exact n4883_0_0j5
  · exact n4883_0_0j6
  · exact n4883_0_0j7
  · exact n4883_0_0j8
  · exact n4883_0_0j9
  · exact n4883_0_0j10
private theorem n4884_0_0j0 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t0
private theorem n4884_0_0j1 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t1
private theorem n4884_0_0j2 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t2
private theorem n4884_0_0j3 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t3
private theorem n4884_0_0j5 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t5
private theorem n4884_0_0j6 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4884_0_0v (fun _ => activeSpan127) n4884_0_0t6
private theorem n4884_0_0j7 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t7
private theorem n4884_0_0j8 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t8
private theorem n4884_0_0j9 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4884_0_0v (by simp) n4884_0_0t9
private theorem n4884_0_0j4 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4884_valid endpointValue4885_valid endpointPass4884_4
private theorem n4884_0_0j10 : SpanFeatureComponent (atomOwner ⟨4884,by decide⟩) 127 (⟨7077817,11059200,by decide,by decide⟩ : ℚ) (⟨16,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4884_valid endpointValue4885_valid endpointPass4884_10
theorem atomReplay4884 : Numerics.SpanFeatureBounds (atomOwner ⟨4884,by decide⟩) (atomSpan ⟨4884,by decide⟩) (atomLeft ⟨4884,by decide⟩) (atomRight ⟨4884,by decide⟩) := by
  have hs : atomSpan ⟨4884,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4884,by decide⟩ = (⟨7077817,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4884,by decide⟩ = (⟨16,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4884_0_0j0
  · exact n4884_0_0j1
  · exact n4884_0_0j2
  · exact n4884_0_0j3
  · exact n4884_0_0j4
  · exact n4884_0_0j5
  · exact n4884_0_0j6
  · exact n4884_0_0j7
  · exact n4884_0_0j8
  · exact n4884_0_0j9
  · exact n4884_0_0j10
private theorem n4885_0_0j0 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t0
private theorem n4885_0_0j1 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t1
private theorem n4885_0_0j2 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t2
private theorem n4885_0_0j3 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t3
private theorem n4885_0_0j5 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t5
private theorem n4885_0_0j6 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4885_0_0v (fun _ => activeSpan128) n4885_0_0t6
private theorem n4885_0_0j7 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t7
private theorem n4885_0_0j8 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t8
private theorem n4885_0_0j9 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4885_0_0v (by simp) n4885_0_0t9
private theorem n4885_0_0j4 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4885_valid endpointValue4886_valid endpointPass4885_4
private theorem n4885_0_0j10 : SpanFeatureComponent (atomOwner ⟨4885,by decide⟩) 128 (⟨16,25,by decide,by decide⟩ : ℚ) (⟨7077959,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4885_valid endpointValue4886_valid endpointPass4885_10
theorem atomReplay4885 : Numerics.SpanFeatureBounds (atomOwner ⟨4885,by decide⟩) (atomSpan ⟨4885,by decide⟩) (atomLeft ⟨4885,by decide⟩) (atomRight ⟨4885,by decide⟩) := by
  have hs : atomSpan ⟨4885,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4885,by decide⟩ = (⟨16,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4885,by decide⟩ = (⟨7077959,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4885_0_0j0
  · exact n4885_0_0j1
  · exact n4885_0_0j2
  · exact n4885_0_0j3
  · exact n4885_0_0j4
  · exact n4885_0_0j5
  · exact n4885_0_0j6
  · exact n4885_0_0j7
  · exact n4885_0_0j8
  · exact n4885_0_0j9
  · exact n4885_0_0j10
private theorem n4886_0_0j0 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t0
private theorem n4886_0_0j1 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t1
private theorem n4886_0_0j2 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t2
private theorem n4886_0_0j3 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t3
private theorem n4886_0_0j5 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t5
private theorem n4886_0_0j6 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4886_0_0v (fun _ => activeSpan128) n4886_0_0t6
private theorem n4886_0_0j7 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t7
private theorem n4886_0_0j8 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t8
private theorem n4886_0_0j9 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4886_0_0v (by simp) n4886_0_0t9
private theorem n4886_0_0j4 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4886_valid endpointValue4887_valid endpointPass4886_4
private theorem n4886_0_0j10 : SpanFeatureComponent (atomOwner ⟨4886,by decide⟩) 128 (⟨7077959,11059200,by decide,by decide⟩ : ℚ) (⟨2097199,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4886_valid endpointValue4887_valid endpointPass4886_10
theorem atomReplay4886 : Numerics.SpanFeatureBounds (atomOwner ⟨4886,by decide⟩) (atomSpan ⟨4886,by decide⟩) (atomLeft ⟨4886,by decide⟩) (atomRight ⟨4886,by decide⟩) := by
  have hs : atomSpan ⟨4886,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4886,by decide⟩ = (⟨7077959,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4886,by decide⟩ = (⟨2097199,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4886_0_0j0
  · exact n4886_0_0j1
  · exact n4886_0_0j2
  · exact n4886_0_0j3
  · exact n4886_0_0j4
  · exact n4886_0_0j5
  · exact n4886_0_0j6
  · exact n4886_0_0j7
  · exact n4886_0_0j8
  · exact n4886_0_0j9
  · exact n4886_0_0j10
private theorem n4887_0_0j0 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t0
private theorem n4887_0_0j1 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t1
private theorem n4887_0_0j2 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t2
private theorem n4887_0_0j3 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t3
private theorem n4887_0_0j5 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t5
private theorem n4887_0_0j6 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4887_0_0v (fun _ => activeSpan128) n4887_0_0t6
private theorem n4887_0_0j7 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t7
private theorem n4887_0_0j8 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t8
private theorem n4887_0_0j9 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4887_0_0v (by simp) n4887_0_0t9
private theorem n4887_0_0j4 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4887_valid endpointValue4888_valid endpointPass4887_4
private theorem n4887_0_0j10 : SpanFeatureComponent (atomOwner ⟨4887,by decide⟩) 128 (⟨2097199,3276800,by decide,by decide⟩ : ℚ) (⟨884771,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4887_valid endpointValue4888_valid endpointPass4887_10
theorem atomReplay4887 : Numerics.SpanFeatureBounds (atomOwner ⟨4887,by decide⟩) (atomSpan ⟨4887,by decide⟩) (atomLeft ⟨4887,by decide⟩) (atomRight ⟨4887,by decide⟩) := by
  have hs : atomSpan ⟨4887,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4887,by decide⟩ = (⟨2097199,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4887,by decide⟩ = (⟨884771,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4887_0_0j0
  · exact n4887_0_0j1
  · exact n4887_0_0j2
  · exact n4887_0_0j3
  · exact n4887_0_0j4
  · exact n4887_0_0j5
  · exact n4887_0_0j6
  · exact n4887_0_0j7
  · exact n4887_0_0j8
  · exact n4887_0_0j9
  · exact n4887_0_0j10
private theorem n4888_0_0j0 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t0
private theorem n4888_0_0j1 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t1
private theorem n4888_0_0j2 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t2
private theorem n4888_0_0j3 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t3
private theorem n4888_0_0j5 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t5
private theorem n4888_0_0j6 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4888_0_0v (fun _ => activeSpan128) n4888_0_0t6
private theorem n4888_0_0j7 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t7
private theorem n4888_0_0j8 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t8
private theorem n4888_0_0j9 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4888_0_0v (by simp) n4888_0_0t9
private theorem n4888_0_0j4 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4888_valid endpointValue4889_valid endpointPass4888_4
private theorem n4888_0_0j10 : SpanFeatureComponent (atomOwner ⟨4888,by decide⟩) 128 (⟨884771,1382400,by decide,by decide⟩ : ℚ) (⟨16778053,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4888_valid endpointValue4889_valid endpointPass4888_10
theorem atomReplay4888 : Numerics.SpanFeatureBounds (atomOwner ⟨4888,by decide⟩) (atomSpan ⟨4888,by decide⟩) (atomLeft ⟨4888,by decide⟩) (atomRight ⟨4888,by decide⟩) := by
  have hs : atomSpan ⟨4888,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4888,by decide⟩ = (⟨884771,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4888,by decide⟩ = (⟨16778053,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4888_0_0j0
  · exact n4888_0_0j1
  · exact n4888_0_0j2
  · exact n4888_0_0j3
  · exact n4888_0_0j4
  · exact n4888_0_0j5
  · exact n4888_0_0j6
  · exact n4888_0_0j7
  · exact n4888_0_0j8
  · exact n4888_0_0j9
  · exact n4888_0_0j10
private theorem n4889_0_0j0 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t0
private theorem n4889_0_0j1 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t1
private theorem n4889_0_0j2 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t2
private theorem n4889_0_0j3 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t3
private theorem n4889_0_0j5 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t5
private theorem n4889_0_0j6 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4889_0_0v (fun _ => activeSpan128) n4889_0_0t6
private theorem n4889_0_0j7 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t7
private theorem n4889_0_0j8 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t8
private theorem n4889_0_0j9 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4889_0_0v (by simp) n4889_0_0t9
private theorem n4889_0_0j4 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4889_valid endpointValue4890_valid endpointPass4889_4
private theorem n4889_0_0j10 : SpanFeatureComponent (atomOwner ⟨4889,by decide⟩) 128 (⟨16778053,26214400,by decide,by decide⟩ : ℚ) (⟨56626579,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4889_valid endpointValue4890_valid endpointPass4889_10
theorem atomReplay4889 : Numerics.SpanFeatureBounds (atomOwner ⟨4889,by decide⟩) (atomSpan ⟨4889,by decide⟩) (atomLeft ⟨4889,by decide⟩) (atomRight ⟨4889,by decide⟩) := by
  have hs : atomSpan ⟨4889,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4889,by decide⟩ = (⟨16778053,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4889,by decide⟩ = (⟨56626579,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4889_0_0j0
  · exact n4889_0_0j1
  · exact n4889_0_0j2
  · exact n4889_0_0j3
  · exact n4889_0_0j4
  · exact n4889_0_0j5
  · exact n4889_0_0j6
  · exact n4889_0_0j7
  · exact n4889_0_0j8
  · exact n4889_0_0j9
  · exact n4889_0_0j10
private theorem n4890_0_0j0 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t0
private theorem n4890_0_0j1 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t1
private theorem n4890_0_0j2 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t2
private theorem n4890_0_0j3 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t3
private theorem n4890_0_0j5 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t5
private theorem n4890_0_0j6 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4890_0_0v (fun _ => activeSpan128) n4890_0_0t6
private theorem n4890_0_0j7 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t7
private theorem n4890_0_0j8 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t8
private theorem n4890_0_0j9 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4890_0_0v (by simp) n4890_0_0t9
private theorem n4890_0_0j4 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4890_valid endpointValue4891_valid endpointPass4890_4
private theorem n4890_0_0j10 : SpanFeatureComponent (atomOwner ⟨4890,by decide⟩) 128 (⟨56626579,88473600,by decide,by decide⟩ : ℚ) (⟨453018349,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4890_valid endpointValue4891_valid endpointPass4890_10
theorem atomReplay4890 : Numerics.SpanFeatureBounds (atomOwner ⟨4890,by decide⟩) (atomSpan ⟨4890,by decide⟩) (atomLeft ⟨4890,by decide⟩) (atomRight ⟨4890,by decide⟩) := by
  have hs : atomSpan ⟨4890,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4890,by decide⟩ = (⟨56626579,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4890,by decide⟩ = (⟨453018349,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4890_0_0j0
  · exact n4890_0_0j1
  · exact n4890_0_0j2
  · exact n4890_0_0j3
  · exact n4890_0_0j4
  · exact n4890_0_0j5
  · exact n4890_0_0j6
  · exact n4890_0_0j7
  · exact n4890_0_0j8
  · exact n4890_0_0j9
  · exact n4890_0_0j10
private theorem n4891_0_0j0 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t0
private theorem n4891_0_0j1 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t1
private theorem n4891_0_0j2 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t2
private theorem n4891_0_0j3 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t3
private theorem n4891_0_0j5 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t5
private theorem n4891_0_0j6 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4891_0_0v (fun _ => activeSpan128) n4891_0_0t6
private theorem n4891_0_0j7 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t7
private theorem n4891_0_0j8 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t8
private theorem n4891_0_0j9 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4891_0_0v (by simp) n4891_0_0t9
private theorem n4891_0_0j4 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4891_valid endpointValue4892_valid endpointPass4891_4
private theorem n4891_0_0j10 : SpanFeatureComponent (atomOwner ⟨4891,by decide⟩) 128 (⟨453018349,707788800,by decide,by decide⟩ : ℚ) (⟨262167,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4891_valid endpointValue4892_valid endpointPass4891_10
theorem atomReplay4891 : Numerics.SpanFeatureBounds (atomOwner ⟨4891,by decide⟩) (atomSpan ⟨4891,by decide⟩) (atomLeft ⟨4891,by decide⟩) (atomRight ⟨4891,by decide⟩) := by
  have hs : atomSpan ⟨4891,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4891,by decide⟩ = (⟨453018349,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4891,by decide⟩ = (⟨262167,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4891_0_0j0
  · exact n4891_0_0j1
  · exact n4891_0_0j2
  · exact n4891_0_0j3
  · exact n4891_0_0j4
  · exact n4891_0_0j5
  · exact n4891_0_0j6
  · exact n4891_0_0j7
  · exact n4891_0_0j8
  · exact n4891_0_0j9
  · exact n4891_0_0j10
private theorem n4892_0_0j0 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t0
private theorem n4892_0_0j1 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t1
private theorem n4892_0_0j2 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t2
private theorem n4892_0_0j3 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t3
private theorem n4892_0_0j5 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t5
private theorem n4892_0_0j6 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4892_0_0v (fun _ => activeSpan128) n4892_0_0t6
private theorem n4892_0_0j7 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t7
private theorem n4892_0_0j8 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t8
private theorem n4892_0_0j9 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4892_0_0v (by simp) n4892_0_0t9
private theorem n4892_0_0j4 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4892_valid endpointValue4893_valid endpointPass4892_4
private theorem n4892_0_0j10 : SpanFeatureComponent (atomOwner ⟨4892,by decide⟩) 128 (⟨262167,409600,by decide,by decide⟩ : ℚ) (⟨453031307,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4892_valid endpointValue4893_valid endpointPass4892_10
theorem atomReplay4892 : Numerics.SpanFeatureBounds (atomOwner ⟨4892,by decide⟩) (atomSpan ⟨4892,by decide⟩) (atomLeft ⟨4892,by decide⟩) (atomRight ⟨4892,by decide⟩) := by
  have hs : atomSpan ⟨4892,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4892,by decide⟩ = (⟨262167,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4892,by decide⟩ = (⟨453031307,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4892_0_0j0
  · exact n4892_0_0j1
  · exact n4892_0_0j2
  · exact n4892_0_0j3
  · exact n4892_0_0j4
  · exact n4892_0_0j5
  · exact n4892_0_0j6
  · exact n4892_0_0j7
  · exact n4892_0_0j8
  · exact n4892_0_0j9
  · exact n4892_0_0j10
private theorem n4893_0_0j0 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t0
private theorem n4893_0_0j1 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t1
private theorem n4893_0_0j2 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t2
private theorem n4893_0_0j3 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t3
private theorem n4893_0_0j5 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t5
private theorem n4893_0_0j6 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4893_0_0v (fun _ => activeSpan128) n4893_0_0t6
private theorem n4893_0_0j7 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t7
private theorem n4893_0_0j8 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t8
private theorem n4893_0_0j9 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4893_0_0v (by simp) n4893_0_0t9
private theorem n4893_0_0j4 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4893_valid endpointValue4894_valid endpointPass4893_4
private theorem n4893_0_0j10 : SpanFeatureComponent (atomOwner ⟨4893,by decide⟩) 128 (⟨453031307,707788800,by decide,by decide⟩ : ℚ) (⟨56629817,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4893_valid endpointValue4894_valid endpointPass4893_10
theorem atomReplay4893 : Numerics.SpanFeatureBounds (atomOwner ⟨4893,by decide⟩) (atomSpan ⟨4893,by decide⟩) (atomLeft ⟨4893,by decide⟩) (atomRight ⟨4893,by decide⟩) := by
  have hs : atomSpan ⟨4893,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4893,by decide⟩ = (⟨453031307,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4893,by decide⟩ = (⟨56629817,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4893_0_0j0
  · exact n4893_0_0j1
  · exact n4893_0_0j2
  · exact n4893_0_0j3
  · exact n4893_0_0j4
  · exact n4893_0_0j5
  · exact n4893_0_0j6
  · exact n4893_0_0j7
  · exact n4893_0_0j8
  · exact n4893_0_0j9
  · exact n4893_0_0j10
private theorem n4894_0_0j0 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t0
private theorem n4894_0_0j1 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t1
private theorem n4894_0_0j2 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t2
private theorem n4894_0_0j3 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t3
private theorem n4894_0_0j5 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t5
private theorem n4894_0_0j6 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4894_0_0v (fun _ => activeSpan128) n4894_0_0t6
private theorem n4894_0_0j7 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t7
private theorem n4894_0_0j8 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t8
private theorem n4894_0_0j9 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4894_0_0v (by simp) n4894_0_0t9
private theorem n4894_0_0j4 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4894_valid endpointValue4895_valid endpointPass4894_4
private theorem n4894_0_0j10 : SpanFeatureComponent (atomOwner ⟨4894,by decide⟩) 128 (⟨56629817,88473600,by decide,by decide⟩ : ℚ) (⟨16779491,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4894_valid endpointValue4895_valid endpointPass4894_10
theorem atomReplay4894 : Numerics.SpanFeatureBounds (atomOwner ⟨4894,by decide⟩) (atomSpan ⟨4894,by decide⟩) (atomLeft ⟨4894,by decide⟩) (atomRight ⟨4894,by decide⟩) := by
  have hs : atomSpan ⟨4894,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4894,by decide⟩ = (⟨56629817,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4894,by decide⟩ = (⟨16779491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4894_0_0j0
  · exact n4894_0_0j1
  · exact n4894_0_0j2
  · exact n4894_0_0j3
  · exact n4894_0_0j4
  · exact n4894_0_0j5
  · exact n4894_0_0j6
  · exact n4894_0_0j7
  · exact n4894_0_0j8
  · exact n4894_0_0j9
  · exact n4894_0_0j10
private theorem n4895_0_0j0 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t0
private theorem n4895_0_0j1 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t1
private theorem n4895_0_0j2 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t2
private theorem n4895_0_0j3 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t3
private theorem n4895_0_0j5 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t5
private theorem n4895_0_0j6 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4895_0_0v (fun _ => activeSpan128) n4895_0_0t6
private theorem n4895_0_0j7 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t7
private theorem n4895_0_0j8 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t8
private theorem n4895_0_0j9 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4895_0_0v (by simp) n4895_0_0t9
private theorem n4895_0_0j4 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4895_valid endpointValue4896_valid endpointPass4895_4
private theorem n4895_0_0j10 : SpanFeatureComponent (atomOwner ⟨4895,by decide⟩) 128 (⟨16779491,26214400,by decide,by decide⟩ : ℚ) (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4895_valid endpointValue4896_valid endpointPass4895_10
theorem atomReplay4895 : Numerics.SpanFeatureBounds (atomOwner ⟨4895,by decide⟩) (atomSpan ⟨4895,by decide⟩) (atomLeft ⟨4895,by decide⟩) (atomRight ⟨4895,by decide⟩) := by
  have hs : atomSpan ⟨4895,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4895,by decide⟩ = (⟨16779491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4895,by decide⟩ = (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4895_0_0j0
  · exact n4895_0_0j1
  · exact n4895_0_0j2
  · exact n4895_0_0j3
  · exact n4895_0_0j4
  · exact n4895_0_0j5
  · exact n4895_0_0j6
  · exact n4895_0_0j7
  · exact n4895_0_0j8
  · exact n4895_0_0j9
  · exact n4895_0_0j10

theorem replayPart152 : CoversIndices AtomReplayed 4864 4896 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4864 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4864
  · intro h
    exact atomReplay4865
  · intro h
    exact atomReplay4866
  · intro h
    exact atomReplay4867
  · intro h
    exact atomReplay4868
  · intro h
    exact atomReplay4869
  · intro h
    exact atomReplay4870
  · intro h
    exact atomReplay4871
  · intro h
    exact atomReplay4872
  · intro h
    exact atomReplay4873
  · intro h
    exact atomReplay4874
  · intro h
    exact atomReplay4875
  · intro h
    exact atomReplay4876
  · intro h
    exact atomReplay4877
  · intro h
    exact atomReplay4878
  · intro h
    exact atomReplay4879
  · intro h
    exact atomReplay4880
  · intro h
    exact atomReplay4881
  · intro h
    exact atomReplay4882
  · intro h
    exact atomReplay4883
  · intro h
    exact atomReplay4884
  · intro h
    exact atomReplay4885
  · intro h
    exact atomReplay4886
  · intro h
    exact atomReplay4887
  · intro h
    exact atomReplay4888
  · intro h
    exact atomReplay4889
  · intro h
    exact atomReplay4890
  · intro h
    exact atomReplay4891
  · intro h
    exact atomReplay4892
  · intro h
    exact atomReplay4893
  · intro h
    exact atomReplay4894
  · intro h
    exact atomReplay4895
end Frankl.CertificateFeature
