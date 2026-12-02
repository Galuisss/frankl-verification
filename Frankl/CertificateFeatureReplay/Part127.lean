import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part127
import Frankl.CertificateFeatureReplay.Part125
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4064_0_0j0 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t0
private theorem n4064_0_0j1 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t1
private theorem n4064_0_0j2 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t2
private theorem n4064_0_0j3 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t3
private theorem n4064_0_0j5 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t5
private theorem n4064_0_0j6 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4064_0_0v (fun _ => activeSpan126) n4064_0_0t6
private theorem n4064_0_0j7 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t7
private theorem n4064_0_0j8 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t8
private theorem n4064_0_0j9 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4064_0_0v (by simp) n4064_0_0t9
private theorem n4064_0_0j4 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4064_valid endpointValue4065_valid endpointPass4064_4
private theorem n4064_0_0j10 : SpanFeatureComponent (atomOwner ⟨4064,by decide⟩) 126 (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) (⟨2077609,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4064_valid endpointValue4065_valid endpointPass4064_10
theorem atomReplay4064 : Numerics.SpanFeatureBounds (atomOwner ⟨4064,by decide⟩) (atomSpan ⟨4064,by decide⟩) (atomLeft ⟨4064,by decide⟩) (atomRight ⟨4064,by decide⟩) := by
  have hs : atomSpan ⟨4064,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4064,by decide⟩ = (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4064,by decide⟩ = (⟨2077609,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4064_0_0j0
  · exact n4064_0_0j1
  · exact n4064_0_0j2
  · exact n4064_0_0j3
  · exact n4064_0_0j4
  · exact n4064_0_0j5
  · exact n4064_0_0j6
  · exact n4064_0_0j7
  · exact n4064_0_0j8
  · exact n4064_0_0j9
  · exact n4064_0_0j10
private theorem n4065_0_0j0 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t0
private theorem n4065_0_0j1 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t1
private theorem n4065_0_0j2 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t2
private theorem n4065_0_0j3 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t3
private theorem n4065_0_0j5 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t5
private theorem n4065_0_0j6 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4065_0_0v (fun _ => activeSpan126) n4065_0_0t6
private theorem n4065_0_0j7 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t7
private theorem n4065_0_0j8 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t8
private theorem n4065_0_0j9 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4065_0_0v (by simp) n4065_0_0t9
private theorem n4065_0_0j4 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4065_valid endpointValue4066_valid endpointPass4065_4
private theorem n4065_0_0j10 : SpanFeatureComponent (atomOwner ⟨4065,by decide⟩) 126 (⟨2077609,3276800,by decide,by decide⟩ : ℚ) (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4065_valid endpointValue4066_valid endpointPass4065_10
theorem atomReplay4065 : Numerics.SpanFeatureBounds (atomOwner ⟨4065,by decide⟩) (atomSpan ⟨4065,by decide⟩) (atomLeft ⟨4065,by decide⟩) (atomRight ⟨4065,by decide⟩) := by
  have hs : atomSpan ⟨4065,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4065,by decide⟩ = (⟨2077609,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4065,by decide⟩ = (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4065_0_0j0
  · exact n4065_0_0j1
  · exact n4065_0_0j2
  · exact n4065_0_0j3
  · exact n4065_0_0j4
  · exact n4065_0_0j5
  · exact n4065_0_0j6
  · exact n4065_0_0j7
  · exact n4065_0_0j8
  · exact n4065_0_0j9
  · exact n4065_0_0j10
private theorem n4066_0_0j0 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t0
private theorem n4066_0_0j1 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t1
private theorem n4066_0_0j2 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t2
private theorem n4066_0_0j3 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t3
private theorem n4066_0_0j5 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t5
private theorem n4066_0_0j6 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4066_0_0v (fun _ => activeSpan126) n4066_0_0t6
private theorem n4066_0_0j7 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t7
private theorem n4066_0_0j8 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t8
private theorem n4066_0_0j9 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4066_0_0v (by simp) n4066_0_0t9
private theorem n4066_0_0j4 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4066_valid endpointValue4067_valid endpointPass4066_4
private theorem n4066_0_0j10 : SpanFeatureComponent (atomOwner ⟨4066,by decide⟩) 126 (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4066_valid endpointValue4067_valid endpointPass4066_10
theorem atomReplay4066 : Numerics.SpanFeatureBounds (atomOwner ⟨4066,by decide⟩) (atomSpan ⟨4066,by decide⟩) (atomLeft ⟨4066,by decide⟩) (atomRight ⟨4066,by decide⟩) := by
  have hs : atomSpan ⟨4066,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4066,by decide⟩ = (⟨28721224007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4066,by decide⟩ = (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4066_0_0j0
  · exact n4066_0_0j1
  · exact n4066_0_0j2
  · exact n4066_0_0j3
  · exact n4066_0_0j4
  · exact n4066_0_0j5
  · exact n4066_0_0j6
  · exact n4066_0_0j7
  · exact n4066_0_0j8
  · exact n4066_0_0j9
  · exact n4066_0_0j10
private theorem n4067_0_0j0 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t0
private theorem n4067_0_0j1 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t1
private theorem n4067_0_0j2 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t2
private theorem n4067_0_0j3 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t3
private theorem n4067_0_0j5 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t5
private theorem n4067_0_0j6 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4067_0_0v (fun _ => activeSpan126) n4067_0_0t6
private theorem n4067_0_0j7 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t7
private theorem n4067_0_0j8 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t8
private theorem n4067_0_0j9 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4067_0_0v (by simp) n4067_0_0t9
private theorem n4067_0_0j4 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4067_valid endpointValue4068_valid endpointPass4067_4
private theorem n4067_0_0j10 : SpanFeatureComponent (atomOwner ⟨4067,by decide⟩) 126 (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4067_valid endpointValue4068_valid endpointPass4067_10
theorem atomReplay4067 : Numerics.SpanFeatureBounds (atomOwner ⟨4067,by decide⟩) (atomSpan ⟨4067,by decide⟩) (atomLeft ⟨4067,by decide⟩) (atomRight ⟨4067,by decide⟩) := by
  have hs : atomSpan ⟨4067,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4067,by decide⟩ = (⟨3590197523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4067,by decide⟩ = (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4067_0_0j0
  · exact n4067_0_0j1
  · exact n4067_0_0j2
  · exact n4067_0_0j3
  · exact n4067_0_0j4
  · exact n4067_0_0j5
  · exact n4067_0_0j6
  · exact n4067_0_0j7
  · exact n4067_0_0j8
  · exact n4067_0_0j9
  · exact n4067_0_0j10
private theorem n4068_0_0j0 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t0
private theorem n4068_0_0j1 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t1
private theorem n4068_0_0j2 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t2
private theorem n4068_0_0j3 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t3
private theorem n4068_0_0j5 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t5
private theorem n4068_0_0j6 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4068_0_0v (fun _ => activeSpan126) n4068_0_0t6
private theorem n4068_0_0j7 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t7
private theorem n4068_0_0j8 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t8
private theorem n4068_0_0j9 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4068_0_0v (by simp) n4068_0_0t9
private theorem n4068_0_0j4 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4068_valid endpointValue4069_valid endpointPass4068_4
private theorem n4068_0_0j10 : SpanFeatureComponent (atomOwner ⟨4068,by decide⟩) 126 (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) (⟨448785773,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4068_valid endpointValue4069_valid endpointPass4068_10
theorem atomReplay4068 : Numerics.SpanFeatureBounds (atomOwner ⟨4068,by decide⟩) (atomSpan ⟨4068,by decide⟩) (atomLeft ⟨4068,by decide⟩) (atomRight ⟨4068,by decide⟩) := by
  have hs : atomSpan ⟨4068,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4068,by decide⟩ = (⟨1063775383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4068,by decide⟩ = (⟨448785773,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4068_0_0j0
  · exact n4068_0_0j1
  · exact n4068_0_0j2
  · exact n4068_0_0j3
  · exact n4068_0_0j4
  · exact n4068_0_0j5
  · exact n4068_0_0j6
  · exact n4068_0_0j7
  · exact n4068_0_0j8
  · exact n4068_0_0j9
  · exact n4068_0_0j10
private theorem n4069_0_0j0 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t0
private theorem n4069_0_0j1 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t1
private theorem n4069_0_0j2 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t2
private theorem n4069_0_0j3 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t3
private theorem n4069_0_0j5 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t5
private theorem n4069_0_0j6 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4069_0_0v (fun _ => activeSpan126) n4069_0_0t6
private theorem n4069_0_0j7 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t7
private theorem n4069_0_0j8 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t8
private theorem n4069_0_0j9 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4069_0_0v (by simp) n4069_0_0t9
private theorem n4069_0_0j4 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4069_valid endpointValue4070_valid endpointPass4069_4
private theorem n4069_0_0j10 : SpanFeatureComponent (atomOwner ⟨4069,by decide⟩) 126 (⟨448785773,707788800,by decide,by decide⟩ : ℚ) (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4069_valid endpointValue4070_valid endpointPass4069_10
theorem atomReplay4069 : Numerics.SpanFeatureBounds (atomOwner ⟨4069,by decide⟩) (atomSpan ⟨4069,by decide⟩) (atomLeft ⟨4069,by decide⟩) (atomRight ⟨4069,by decide⟩) := by
  have hs : atomSpan ⟨4069,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4069,by decide⟩ = (⟨448785773,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4069,by decide⟩ = (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4069_0_0j0
  · exact n4069_0_0j1
  · exact n4069_0_0j2
  · exact n4069_0_0j3
  · exact n4069_0_0j4
  · exact n4069_0_0j5
  · exact n4069_0_0j6
  · exact n4069_0_0j7
  · exact n4069_0_0j8
  · exact n4069_0_0j9
  · exact n4069_0_0j10
private theorem n4070_0_0j0 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t0
private theorem n4070_0_0j1 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t1
private theorem n4070_0_0j2 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t2
private theorem n4070_0_0j3 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t3
private theorem n4070_0_0j5 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t5
private theorem n4070_0_0j6 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4070_0_0v (fun _ => activeSpan126) n4070_0_0t6
private theorem n4070_0_0j7 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t7
private theorem n4070_0_0j8 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t8
private theorem n4070_0_0j9 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4070_0_0v (by simp) n4070_0_0t9
private theorem n4070_0_0j4 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4070_valid endpointValue4071_valid endpointPass4070_4
private theorem n4070_0_0j10 : SpanFeatureComponent (atomOwner ⟨4070,by decide⟩) 126 (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) (⟨132976827,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4070_valid endpointValue4071_valid endpointPass4070_10
theorem atomReplay4070 : Numerics.SpanFeatureBounds (atomOwner ⟨4070,by decide⟩) (atomSpan ⟨4070,by decide⟩) (atomLeft ⟨4070,by decide⟩) (atomRight ⟨4070,by decide⟩) := by
  have hs : atomSpan ⟨4070,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4070,by decide⟩ = (⟨28722642571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4070,by decide⟩ = (⟨132976827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4070_0_0j0
  · exact n4070_0_0j1
  · exact n4070_0_0j2
  · exact n4070_0_0j3
  · exact n4070_0_0j4
  · exact n4070_0_0j5
  · exact n4070_0_0j6
  · exact n4070_0_0j7
  · exact n4070_0_0j8
  · exact n4070_0_0j9
  · exact n4070_0_0j10
private theorem n4071_0_0j0 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t0
private theorem n4071_0_0j1 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t1
private theorem n4071_0_0j2 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t2
private theorem n4071_0_0j3 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t3
private theorem n4071_0_0j5 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t5
private theorem n4071_0_0j6 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4071_0_0v (fun _ => activeSpan126) n4071_0_0t6
private theorem n4071_0_0j7 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t7
private theorem n4071_0_0j8 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t8
private theorem n4071_0_0j9 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4071_0_0v (by simp) n4071_0_0t9
private theorem n4071_0_0j4 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4071_valid endpointValue4072_valid endpointPass4071_4
private theorem n4071_0_0j10 : SpanFeatureComponent (atomOwner ⟨4071,by decide⟩) 126 (⟨132976827,209715200,by decide,by decide⟩ : ℚ) (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4071_valid endpointValue4072_valid endpointPass4071_10
theorem atomReplay4071 : Numerics.SpanFeatureBounds (atomOwner ⟨4071,by decide⟩) (atomSpan ⟨4071,by decide⟩) (atomLeft ⟨4071,by decide⟩) (atomRight ⟨4071,by decide⟩) := by
  have hs : atomSpan ⟨4071,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4071,by decide⟩ = (⟨132976827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4071,by decide⟩ = (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4071_0_0j0
  · exact n4071_0_0j1
  · exact n4071_0_0j2
  · exact n4071_0_0j3
  · exact n4071_0_0j4
  · exact n4071_0_0j5
  · exact n4071_0_0j6
  · exact n4071_0_0j7
  · exact n4071_0_0j8
  · exact n4071_0_0j9
  · exact n4071_0_0j10
private theorem n4072_0_0j0 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t0
private theorem n4072_0_0j1 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t1
private theorem n4072_0_0j2 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t2
private theorem n4072_0_0j3 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t3
private theorem n4072_0_0j5 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t5
private theorem n4072_0_0j6 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4072_0_0v (fun _ => activeSpan126) n4072_0_0t6
private theorem n4072_0_0j7 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t7
private theorem n4072_0_0j8 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t8
private theorem n4072_0_0j9 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4072_0_0v (by simp) n4072_0_0t9
private theorem n4072_0_0j4 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4072_valid endpointValue4073_valid endpointPass4072_4
private theorem n4072_0_0j10 : SpanFeatureComponent (atomOwner ⟨4072,by decide⟩) 126 (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) (⟨7012621,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4072_valid endpointValue4073_valid endpointPass4072_10
theorem atomReplay4072 : Numerics.SpanFeatureBounds (atomOwner ⟨4072,by decide⟩) (atomSpan ⟨4072,by decide⟩) (atomLeft ⟨4072,by decide⟩) (atomRight ⟨4072,by decide⟩) := by
  have hs : atomSpan ⟨4072,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4072,by decide⟩ = (⟨28723345649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4072,by decide⟩ = (⟨7012621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4072_0_0j0
  · exact n4072_0_0j1
  · exact n4072_0_0j2
  · exact n4072_0_0j3
  · exact n4072_0_0j4
  · exact n4072_0_0j5
  · exact n4072_0_0j6
  · exact n4072_0_0j7
  · exact n4072_0_0j8
  · exact n4072_0_0j9
  · exact n4072_0_0j10
private theorem n4073_0_0j0 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t0
private theorem n4073_0_0j1 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t1
private theorem n4073_0_0j2 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t2
private theorem n4073_0_0j3 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t3
private theorem n4073_0_0j5 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t5
private theorem n4073_0_0j6 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4073_0_0v (fun _ => activeSpan126) n4073_0_0t6
private theorem n4073_0_0j7 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t7
private theorem n4073_0_0j8 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t8
private theorem n4073_0_0j9 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4073_0_0v (by simp) n4073_0_0t9
private theorem n4073_0_0j4 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4073_valid endpointValue4074_valid endpointPass4073_4
private theorem n4073_0_0j10 : SpanFeatureComponent (atomOwner ⟨4073,by decide⟩) 126 (⟨7012621,11059200,by decide,by decide⟩ : ℚ) (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4073_valid endpointValue4074_valid endpointPass4073_10
theorem atomReplay4073 : Numerics.SpanFeatureBounds (atomOwner ⟨4073,by decide⟩) (atomSpan ⟨4073,by decide⟩) (atomLeft ⟨4073,by decide⟩) (atomRight ⟨4073,by decide⟩) := by
  have hs : atomSpan ⟨4073,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4073,by decide⟩ = (⟨7012621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4073,by decide⟩ = (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4073_0_0j0
  · exact n4073_0_0j1
  · exact n4073_0_0j2
  · exact n4073_0_0j3
  · exact n4073_0_0j4
  · exact n4073_0_0j5
  · exact n4073_0_0j6
  · exact n4073_0_0j7
  · exact n4073_0_0j8
  · exact n4073_0_0j9
  · exact n4073_0_0j10
private theorem n4074_0_0j0 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t0
private theorem n4074_0_0j1 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t1
private theorem n4074_0_0j2 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t2
private theorem n4074_0_0j3 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t3
private theorem n4074_0_0j5 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t5
private theorem n4074_0_0j6 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4074_0_0v (fun _ => activeSpan126) n4074_0_0t6
private theorem n4074_0_0j7 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t7
private theorem n4074_0_0j8 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t8
private theorem n4074_0_0j9 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4074_0_0v (by simp) n4074_0_0t9
private theorem n4074_0_0j4 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4074_valid endpointValue4075_valid endpointPass4074_4
private theorem n4074_0_0j10 : SpanFeatureComponent (atomOwner ⟨4074,by decide⟩) 126 (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4074_valid endpointValue4075_valid endpointPass4074_10
theorem atomReplay4074 : Numerics.SpanFeatureBounds (atomOwner ⟨4074,by decide⟩) (atomSpan ⟨4074,by decide⟩) (atomLeft ⟨4074,by decide⟩) (atomRight ⟨4074,by decide⟩) := by
  have hs : atomSpan ⟨4074,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4074,by decide⟩ = (⟨1063853501,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4074,by decide⟩ = (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4074_0_0j0
  · exact n4074_0_0j1
  · exact n4074_0_0j2
  · exact n4074_0_0j3
  · exact n4074_0_0j4
  · exact n4074_0_0j5
  · exact n4074_0_0j6
  · exact n4074_0_0j7
  · exact n4074_0_0j8
  · exact n4074_0_0j9
  · exact n4074_0_0j10
private theorem n4075_0_0j0 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t0
private theorem n4075_0_0j1 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t1
private theorem n4075_0_0j2 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t2
private theorem n4075_0_0j3 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t3
private theorem n4075_0_0j5 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t5
private theorem n4075_0_0j6 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4075_0_0v (fun _ => activeSpan126) n4075_0_0t6
private theorem n4075_0_0j7 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t7
private theorem n4075_0_0j8 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t8
private theorem n4075_0_0j9 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4075_0_0v (by simp) n4075_0_0t9
private theorem n4075_0_0j4 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4075_valid endpointValue4076_valid endpointPass4075_4
private theorem n4075_0_0j10 : SpanFeatureComponent (atomOwner ⟨4075,by decide⟩) 126 (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4075_valid endpointValue4076_valid endpointPass4075_10
theorem atomReplay4075 : Numerics.SpanFeatureBounds (atomOwner ⟨4075,by decide⟩) (atomSpan ⟨4075,by decide⟩) (atomLeft ⟨4075,by decide⟩) (atomRight ⟨4075,by decide⟩) := by
  have hs : atomSpan ⟨4075,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4075,by decide⟩ = (⟨3590549047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4075,by decide⟩ = (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4075_0_0j0
  · exact n4075_0_0j1
  · exact n4075_0_0j2
  · exact n4075_0_0j3
  · exact n4075_0_0j4
  · exact n4075_0_0j5
  · exact n4075_0_0j6
  · exact n4075_0_0j7
  · exact n4075_0_0j8
  · exact n4075_0_0j9
  · exact n4075_0_0j10
private theorem n4076_0_0j0 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t0
private theorem n4076_0_0j1 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t1
private theorem n4076_0_0j2 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t2
private theorem n4076_0_0j3 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t3
private theorem n4076_0_0j5 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t5
private theorem n4076_0_0j6 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4076_0_0v (fun _ => activeSpan126) n4076_0_0t6
private theorem n4076_0_0j7 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t7
private theorem n4076_0_0j8 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t8
private theorem n4076_0_0j9 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4076_0_0v (by simp) n4076_0_0t9
private theorem n4076_0_0j4 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4076_valid endpointValue4077_valid endpointPass4076_4
private theorem n4076_0_0j10 : SpanFeatureComponent (atomOwner ⟨4076,by decide⟩) 126 (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) (⟨16623313,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4076_valid endpointValue4077_valid endpointPass4076_10
theorem atomReplay4076 : Numerics.SpanFeatureBounds (atomOwner ⟨4076,by decide⟩) (atomSpan ⟨4076,by decide⟩) (atomLeft ⟨4076,by decide⟩) (atomRight ⟨4076,by decide⟩) := by
  have hs : atomSpan ⟨4076,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4076,by decide⟩ = (⟨28724739157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4076,by decide⟩ = (⟨16623313,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4076_0_0j0
  · exact n4076_0_0j1
  · exact n4076_0_0j2
  · exact n4076_0_0j3
  · exact n4076_0_0j4
  · exact n4076_0_0j5
  · exact n4076_0_0j6
  · exact n4076_0_0j7
  · exact n4076_0_0j8
  · exact n4076_0_0j9
  · exact n4076_0_0j10
private theorem n4077_0_0j0 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t0
private theorem n4077_0_0j1 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t1
private theorem n4077_0_0j2 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t2
private theorem n4077_0_0j3 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t3
private theorem n4077_0_0j5 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t5
private theorem n4077_0_0j6 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4077_0_0v (fun _ => activeSpan126) n4077_0_0t6
private theorem n4077_0_0j7 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t7
private theorem n4077_0_0j8 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t8
private theorem n4077_0_0j9 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4077_0_0v (by simp) n4077_0_0t9
private theorem n4077_0_0j4 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4077_valid endpointValue4078_valid endpointPass4077_4
private theorem n4077_0_0j10 : SpanFeatureComponent (atomOwner ⟨4077,by decide⟩) 126 (⟨16623313,26214400,by decide,by decide⟩ : ℚ) (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4077_valid endpointValue4078_valid endpointPass4077_10
theorem atomReplay4077 : Numerics.SpanFeatureBounds (atomOwner ⟨4077,by decide⟩) (atomSpan ⟨4077,by decide⟩) (atomLeft ⟨4077,by decide⟩) (atomRight ⟨4077,by decide⟩) := by
  have hs : atomSpan ⟨4077,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4077,by decide⟩ = (⟨16623313,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4077,by decide⟩ = (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4077_0_0j0
  · exact n4077_0_0j1
  · exact n4077_0_0j2
  · exact n4077_0_0j3
  · exact n4077_0_0j4
  · exact n4077_0_0j5
  · exact n4077_0_0j6
  · exact n4077_0_0j7
  · exact n4077_0_0j8
  · exact n4077_0_0j9
  · exact n4077_0_0j10
private theorem n4078_0_0j0 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t0
private theorem n4078_0_0j1 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t1
private theorem n4078_0_0j2 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t2
private theorem n4078_0_0j3 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t3
private theorem n4078_0_0j5 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t5
private theorem n4078_0_0j6 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4078_0_0v (fun _ => activeSpan126) n4078_0_0t6
private theorem n4078_0_0j7 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t7
private theorem n4078_0_0j8 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t8
private theorem n4078_0_0j9 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4078_0_0v (by simp) n4078_0_0t9
private theorem n4078_0_0j4 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4078_valid endpointValue4079_valid endpointPass4078_4
private theorem n4078_0_0j10 : SpanFeatureComponent (atomOwner ⟨4078,by decide⟩) 126 (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4078_valid endpointValue4079_valid endpointPass4078_10
theorem atomReplay4078 : Numerics.SpanFeatureBounds (atomOwner ⟨4078,by decide⟩) (atomSpan ⟨4078,by decide⟩) (atomLeft ⟨4078,by decide⟩) (atomRight ⟨4078,by decide⟩) := by
  have hs : atomSpan ⟨4078,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4078,by decide⟩ = (⟨28725429491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4078,by decide⟩ = (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4078_0_0j0
  · exact n4078_0_0j1
  · exact n4078_0_0j2
  · exact n4078_0_0j3
  · exact n4078_0_0j4
  · exact n4078_0_0j5
  · exact n4078_0_0j6
  · exact n4078_0_0j7
  · exact n4078_0_0j8
  · exact n4078_0_0j9
  · exact n4078_0_0j10
private theorem n4079_0_0j0 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t0
private theorem n4079_0_0j1 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t1
private theorem n4079_0_0j2 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t2
private theorem n4079_0_0j3 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t3
private theorem n4079_0_0j5 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t5
private theorem n4079_0_0j6 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4079_0_0v (fun _ => activeSpan126) n4079_0_0t6
private theorem n4079_0_0j7 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t7
private theorem n4079_0_0j8 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t8
private theorem n4079_0_0j9 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4079_0_0v (by simp) n4079_0_0t9
private theorem n4079_0_0j4 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4079_valid endpointValue4080_valid endpointPass4079_4
private theorem n4079_0_0j10 : SpanFeatureComponent (atomOwner ⟨4079,by decide⟩) 126 (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4079_valid endpointValue4080_valid endpointPass4079_10
theorem atomReplay4079 : Numerics.SpanFeatureBounds (atomOwner ⟨4079,by decide⟩) (atomSpan ⟨4079,by decide⟩) (atomLeft ⟨4079,by decide⟩) (atomRight ⟨4079,by decide⟩) := by
  have hs : atomSpan ⟨4079,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4079,by decide⟩ = (⟨3590721629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4079,by decide⟩ = (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4079_0_0j0
  · exact n4079_0_0j1
  · exact n4079_0_0j2
  · exact n4079_0_0j3
  · exact n4079_0_0j4
  · exact n4079_0_0j5
  · exact n4079_0_0j6
  · exact n4079_0_0j7
  · exact n4079_0_0j8
  · exact n4079_0_0j9
  · exact n4079_0_0j10
private theorem n4080_0_0j0 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t0
private theorem n4080_0_0j1 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t1
private theorem n4080_0_0j2 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t2
private theorem n4080_0_0j3 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t3
private theorem n4080_0_0j5 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t5
private theorem n4080_0_0j6 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4080_0_0v (fun _ => activeSpan126) n4080_0_0t6
private theorem n4080_0_0j7 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t7
private theorem n4080_0_0j8 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t8
private theorem n4080_0_0j9 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4080_0_0v (by simp) n4080_0_0t9
private theorem n4080_0_0j4 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4080_valid endpointValue4081_valid endpointPass4080_4
private theorem n4080_0_0j10 : SpanFeatureComponent (atomOwner ⟨4080,by decide⟩) 126 (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) (⟨56106361,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4080_valid endpointValue4081_valid endpointPass4080_10
theorem atomReplay4080 : Numerics.SpanFeatureBounds (atomOwner ⟨4080,by decide⟩) (atomSpan ⟨4080,by decide⟩) (atomLeft ⟨4080,by decide⟩) (atomRight ⟨4080,by decide⟩) := by
  have hs : atomSpan ⟨4080,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4080,by decide⟩ = (⟨1063930203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4080,by decide⟩ = (⟨56106361,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4080_0_0j0
  · exact n4080_0_0j1
  · exact n4080_0_0j2
  · exact n4080_0_0j3
  · exact n4080_0_0j4
  · exact n4080_0_0j5
  · exact n4080_0_0j6
  · exact n4080_0_0j7
  · exact n4080_0_0j8
  · exact n4080_0_0j9
  · exact n4080_0_0j10
private theorem n4081_0_0j0 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t0
private theorem n4081_0_0j1 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t1
private theorem n4081_0_0j2 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t2
private theorem n4081_0_0j3 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t3
private theorem n4081_0_0j5 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t5
private theorem n4081_0_0j6 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4081_0_0v (fun _ => activeSpan126) n4081_0_0t6
private theorem n4081_0_0j7 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t7
private theorem n4081_0_0j8 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t8
private theorem n4081_0_0j9 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4081_0_0v (by simp) n4081_0_0t9
private theorem n4081_0_0j4 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4081_valid endpointValue4082_valid endpointPass4081_4
private theorem n4081_0_0j10 : SpanFeatureComponent (atomOwner ⟨4081,by decide⟩) 126 (⟨56106361,88473600,by decide,by decide⟩ : ℚ) (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4081_valid endpointValue4082_valid endpointPass4081_10
theorem atomReplay4081 : Numerics.SpanFeatureBounds (atomOwner ⟨4081,by decide⟩) (atomSpan ⟨4081,by decide⟩) (atomLeft ⟨4081,by decide⟩) (atomRight ⟨4081,by decide⟩) := by
  have hs : atomSpan ⟨4081,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4081,by decide⟩ = (⟨56106361,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4081,by decide⟩ = (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4081_0_0j0
  · exact n4081_0_0j1
  · exact n4081_0_0j2
  · exact n4081_0_0j3
  · exact n4081_0_0j4
  · exact n4081_0_0j5
  · exact n4081_0_0j6
  · exact n4081_0_0j7
  · exact n4081_0_0j8
  · exact n4081_0_0j9
  · exact n4081_0_0j10
private theorem n4082_0_0j0 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t0
private theorem n4082_0_0j1 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t1
private theorem n4082_0_0j2 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t2
private theorem n4082_0_0j3 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t3
private theorem n4082_0_0j5 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t5
private theorem n4082_0_0j6 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4082_0_0v (fun _ => activeSpan126) n4082_0_0t6
private theorem n4082_0_0j7 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t7
private theorem n4082_0_0j8 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t8
private theorem n4082_0_0j9 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4082_0_0v (by simp) n4082_0_0t9
private theorem n4082_0_0j4 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4082_valid endpointValue4083_valid endpointPass4082_4
private theorem n4082_0_0j10 : SpanFeatureComponent (atomOwner ⟨4082,by decide⟩) 126 (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) (⟨132996001,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4082_valid endpointValue4083_valid endpointPass4082_10
theorem atomReplay4082 : Numerics.SpanFeatureBounds (atomOwner ⟨4082,by decide⟩) (atomSpan ⟨4082,by decide⟩) (atomLeft ⟨4082,by decide⟩) (atomRight ⟨4082,by decide⟩) := by
  have hs : atomSpan ⟨4082,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4082,by decide⟩ = (⟨28726797079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4082,by decide⟩ = (⟨132996001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4082_0_0j0
  · exact n4082_0_0j1
  · exact n4082_0_0j2
  · exact n4082_0_0j3
  · exact n4082_0_0j4
  · exact n4082_0_0j5
  · exact n4082_0_0j6
  · exact n4082_0_0j7
  · exact n4082_0_0j8
  · exact n4082_0_0j9
  · exact n4082_0_0j10
private theorem n4083_0_0j0 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t0
private theorem n4083_0_0j1 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t1
private theorem n4083_0_0j2 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t2
private theorem n4083_0_0j3 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t3
private theorem n4083_0_0j5 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t5
private theorem n4083_0_0j6 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4083_0_0v (fun _ => activeSpan126) n4083_0_0t6
private theorem n4083_0_0j7 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t7
private theorem n4083_0_0j8 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t8
private theorem n4083_0_0j9 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4083_0_0v (by simp) n4083_0_0t9
private theorem n4083_0_0j4 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4083_valid endpointValue4084_valid endpointPass4083_4
private theorem n4083_0_0j10 : SpanFeatureComponent (atomOwner ⟨4083,by decide⟩) 126 (⟨132996001,209715200,by decide,by decide⟩ : ℚ) (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4083_valid endpointValue4084_valid endpointPass4083_10
theorem atomReplay4083 : Numerics.SpanFeatureBounds (atomOwner ⟨4083,by decide⟩) (atomSpan ⟨4083,by decide⟩) (atomLeft ⟨4083,by decide⟩) (atomRight ⟨4083,by decide⟩) := by
  have hs : atomSpan ⟨4083,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4083,by decide⟩ = (⟨132996001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4083,by decide⟩ = (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4083_0_0j0
  · exact n4083_0_0j1
  · exact n4083_0_0j2
  · exact n4083_0_0j3
  · exact n4083_0_0j4
  · exact n4083_0_0j5
  · exact n4083_0_0j6
  · exact n4083_0_0j7
  · exact n4083_0_0j8
  · exact n4083_0_0j9
  · exact n4083_0_0j10
private theorem n4084_0_0j0 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t0
private theorem n4084_0_0j1 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t1
private theorem n4084_0_0j2 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t2
private theorem n4084_0_0j3 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t3
private theorem n4084_0_0j5 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t5
private theorem n4084_0_0j6 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4084_0_0v (fun _ => activeSpan126) n4084_0_0t6
private theorem n4084_0_0j7 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t7
private theorem n4084_0_0j8 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t8
private theorem n4084_0_0j9 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4084_0_0v (by simp) n4084_0_0t9
private theorem n4084_0_0j4 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4084_valid endpointValue4085_valid endpointPass4084_4
private theorem n4084_0_0j10 : SpanFeatureComponent (atomOwner ⟨4084,by decide⟩) 126 (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) (⟨448872049,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4084_valid endpointValue4085_valid endpointPass4084_10
theorem atomReplay4084 : Numerics.SpanFeatureBounds (atomOwner ⟨4084,by decide⟩) (atomSpan ⟨4084,by decide⟩) (atomLeft ⟨4084,by decide⟩) (atomRight ⟨4084,by decide⟩) := by
  have hs : atomSpan ⟨4084,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4084,by decide⟩ = (⟨28727474237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4084,by decide⟩ = (⟨448872049,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4084_0_0j0
  · exact n4084_0_0j1
  · exact n4084_0_0j2
  · exact n4084_0_0j3
  · exact n4084_0_0j4
  · exact n4084_0_0j5
  · exact n4084_0_0j6
  · exact n4084_0_0j7
  · exact n4084_0_0j8
  · exact n4084_0_0j9
  · exact n4084_0_0j10
private theorem n4085_0_0j0 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t0
private theorem n4085_0_0j1 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t1
private theorem n4085_0_0j2 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t2
private theorem n4085_0_0j3 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t3
private theorem n4085_0_0j5 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t5
private theorem n4085_0_0j6 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4085_0_0v (fun _ => activeSpan126) n4085_0_0t6
private theorem n4085_0_0j7 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t7
private theorem n4085_0_0j8 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t8
private theorem n4085_0_0j9 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4085_0_0v (by simp) n4085_0_0t9
private theorem n4085_0_0j4 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4085_valid endpointValue4086_valid endpointPass4085_4
private theorem n4085_0_0j10 : SpanFeatureComponent (atomOwner ⟨4085,by decide⟩) 126 (⟨448872049,707788800,by decide,by decide⟩ : ℚ) (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4085_valid endpointValue4086_valid endpointPass4085_10
theorem atomReplay4085 : Numerics.SpanFeatureBounds (atomOwner ⟨4085,by decide⟩) (atomSpan ⟨4085,by decide⟩) (atomLeft ⟨4085,by decide⟩) (atomRight ⟨4085,by decide⟩) := by
  have hs : atomSpan ⟨4085,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4085,by decide⟩ = (⟨448872049,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4085,by decide⟩ = (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4085_0_0j0
  · exact n4085_0_0j1
  · exact n4085_0_0j2
  · exact n4085_0_0j3
  · exact n4085_0_0j4
  · exact n4085_0_0j5
  · exact n4085_0_0j6
  · exact n4085_0_0j7
  · exact n4085_0_0j8
  · exact n4085_0_0j9
  · exact n4085_0_0j10
private theorem n4086_0_0j0 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t0
private theorem n4086_0_0j1 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t1
private theorem n4086_0_0j2 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t2
private theorem n4086_0_0j3 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t3
private theorem n4086_0_0j5 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t5
private theorem n4086_0_0j6 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4086_0_0v (fun _ => activeSpan126) n4086_0_0t6
private theorem n4086_0_0j7 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t7
private theorem n4086_0_0j8 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t8
private theorem n4086_0_0j9 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4086_0_0v (by simp) n4086_0_0t9
private theorem n4086_0_0j4 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4086_valid endpointValue4087_valid endpointPass4086_4
private theorem n4086_0_0j10 : SpanFeatureComponent (atomOwner ⟨4086,by decide⟩) 126 (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4086_valid endpointValue4087_valid endpointPass4086_10
theorem atomReplay4086 : Numerics.SpanFeatureBounds (atomOwner ⟨4086,by decide⟩) (atomSpan ⟨4086,by decide⟩) (atomLeft ⟨4086,by decide⟩) (atomRight ⟨4086,by decide⟩) := by
  have hs : atomSpan ⟨4086,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4086,by decide⟩ = (⟨1064005441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4086,by decide⟩ = (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4086_0_0j0
  · exact n4086_0_0j1
  · exact n4086_0_0j2
  · exact n4086_0_0j3
  · exact n4086_0_0j4
  · exact n4086_0_0j5
  · exact n4086_0_0j6
  · exact n4086_0_0j7
  · exact n4086_0_0j8
  · exact n4086_0_0j9
  · exact n4086_0_0j10
private theorem n4087_0_0j0 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t0
private theorem n4087_0_0j1 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t1
private theorem n4087_0_0j2 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t2
private theorem n4087_0_0j3 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t3
private theorem n4087_0_0j5 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t5
private theorem n4087_0_0j6 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4087_0_0v (fun _ => activeSpan126) n4087_0_0t6
private theorem n4087_0_0j7 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t7
private theorem n4087_0_0j8 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t8
private theorem n4087_0_0j9 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4087_0_0v (by simp) n4087_0_0t9
private theorem n4087_0_0j4 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4087_valid endpointValue4088_valid endpointPass4087_4
private theorem n4087_0_0j10 : SpanFeatureComponent (atomOwner ⟨4087,by decide⟩) 126 (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4087_valid endpointValue4088_valid endpointPass4087_10
theorem atomReplay4087 : Numerics.SpanFeatureBounds (atomOwner ⟨4087,by decide⟩) (atomSpan ⟨4087,by decide⟩) (atomLeft ⟨4087,by decide⟩) (atomRight ⟨4087,by decide⟩) := by
  have hs : atomSpan ⟨4087,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4087,by decide⟩ = (⟨3591060193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4087,by decide⟩ = (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4087_0_0j0
  · exact n4087_0_0j1
  · exact n4087_0_0j2
  · exact n4087_0_0j3
  · exact n4087_0_0j4
  · exact n4087_0_0j5
  · exact n4087_0_0j6
  · exact n4087_0_0j7
  · exact n4087_0_0j8
  · exact n4087_0_0j9
  · exact n4087_0_0j10
private theorem n4088_0_0j0 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t0
private theorem n4088_0_0j1 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t1
private theorem n4088_0_0j2 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t2
private theorem n4088_0_0j3 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t3
private theorem n4088_0_0j5 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t5
private theorem n4088_0_0j6 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4088_0_0v (fun _ => activeSpan126) n4088_0_0t6
private theorem n4088_0_0j7 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t7
private theorem n4088_0_0j8 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t8
private theorem n4088_0_0j9 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4088_0_0v (by simp) n4088_0_0t9
private theorem n4088_0_0j4 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4088_valid endpointValue4089_valid endpointPass4088_4
private theorem n4088_0_0j10 : SpanFeatureComponent (atomOwner ⟨4088,by decide⟩) 126 (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) (⟨4059,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4088_valid endpointValue4089_valid endpointPass4088_10
theorem atomReplay4088 : Numerics.SpanFeatureBounds (atomOwner ⟨4088,by decide⟩) (atomSpan ⟨4088,by decide⟩) (atomLeft ⟨4088,by decide⟩) (atomRight ⟨4088,by decide⟩) := by
  have hs : atomSpan ⟨4088,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4088,by decide⟩ = (⟨28728815041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4088,by decide⟩ = (⟨4059,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4088_0_0j0
  · exact n4088_0_0j1
  · exact n4088_0_0j2
  · exact n4088_0_0j3
  · exact n4088_0_0j4
  · exact n4088_0_0j5
  · exact n4088_0_0j6
  · exact n4088_0_0j7
  · exact n4088_0_0j8
  · exact n4088_0_0j9
  · exact n4088_0_0j10
private theorem n4089_0_0j0 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t0
private theorem n4089_0_0j1 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t1
private theorem n4089_0_0j2 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t2
private theorem n4089_0_0j3 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t3
private theorem n4089_0_0j5 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t5
private theorem n4089_0_0j6 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4089_0_0v (fun _ => activeSpan126) n4089_0_0t6
private theorem n4089_0_0j7 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t7
private theorem n4089_0_0j8 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t8
private theorem n4089_0_0j9 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4089_0_0v (by simp) n4089_0_0t9
private theorem n4089_0_0j4 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4089_valid endpointValue4090_valid endpointPass4089_4
private theorem n4089_0_0j10 : SpanFeatureComponent (atomOwner ⟨4089,by decide⟩) 126 (⟨4059,6400,by decide,by decide⟩ : ℚ) (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4089_valid endpointValue4090_valid endpointPass4089_10
theorem atomReplay4089 : Numerics.SpanFeatureBounds (atomOwner ⟨4089,by decide⟩) (atomSpan ⟨4089,by decide⟩) (atomLeft ⟨4089,by decide⟩) (atomRight ⟨4089,by decide⟩) := by
  have hs : atomSpan ⟨4089,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4089,by decide⟩ = (⟨4059,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4089,by decide⟩ = (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4089_0_0j0
  · exact n4089_0_0j1
  · exact n4089_0_0j2
  · exact n4089_0_0j3
  · exact n4089_0_0j4
  · exact n4089_0_0j5
  · exact n4089_0_0j6
  · exact n4089_0_0j7
  · exact n4089_0_0j8
  · exact n4089_0_0j9
  · exact n4089_0_0j10
private theorem n4090_0_0j0 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t0
private theorem n4090_0_0j1 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t1
private theorem n4090_0_0j2 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t2
private theorem n4090_0_0j3 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t3
private theorem n4090_0_0j5 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t5
private theorem n4090_0_0j6 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4090_0_0v (fun _ => activeSpan126) n4090_0_0t6
private theorem n4090_0_0j7 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t7
private theorem n4090_0_0j8 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t8
private theorem n4090_0_0j9 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4090_0_0v (by simp) n4090_0_0t9
private theorem n4090_0_0j4 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4090_valid endpointValue4091_valid endpointPass4090_4
private theorem n4090_0_0j10 : SpanFeatureComponent (atomOwner ⟨4090,by decide⟩) 126 (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4090_valid endpointValue4091_valid endpointPass4090_10
theorem atomReplay4090 : Numerics.SpanFeatureBounds (atomOwner ⟨4090,by decide⟩) (atomSpan ⟨4090,by decide⟩) (atomLeft ⟨4090,by decide⟩) (atomRight ⟨4090,by decide⟩) := by
  have hs : atomSpan ⟨4090,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4090,by decide⟩ = (⟨28729478591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4090,by decide⟩ = (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4090_0_0j0
  · exact n4090_0_0j1
  · exact n4090_0_0j2
  · exact n4090_0_0j3
  · exact n4090_0_0j4
  · exact n4090_0_0j5
  · exact n4090_0_0j6
  · exact n4090_0_0j7
  · exact n4090_0_0j8
  · exact n4090_0_0j9
  · exact n4090_0_0j10
private theorem n4091_0_0j0 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t0
private theorem n4091_0_0j1 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t1
private theorem n4091_0_0j2 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t2
private theorem n4091_0_0j3 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t3
private theorem n4091_0_0j5 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t5
private theorem n4091_0_0j6 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4091_0_0v (fun _ => activeSpan126) n4091_0_0t6
private theorem n4091_0_0j7 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t7
private theorem n4091_0_0j8 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t8
private theorem n4091_0_0j9 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4091_0_0v (by simp) n4091_0_0t9
private theorem n4091_0_0j4 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4091_valid endpointValue4092_valid endpointPass4091_4
private theorem n4091_0_0j10 : SpanFeatureComponent (atomOwner ⟨4091,by decide⟩) 126 (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4091_valid endpointValue4092_valid endpointPass4091_10
theorem atomReplay4091 : Numerics.SpanFeatureBounds (atomOwner ⟨4091,by decide⟩) (atomSpan ⟨4091,by decide⟩) (atomLeft ⟨4091,by decide⟩) (atomRight ⟨4091,by decide⟩) := by
  have hs : atomSpan ⟨4091,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4091,by decide⟩ = (⟨3591226079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4091,by decide⟩ = (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4091_0_0j0
  · exact n4091_0_0j1
  · exact n4091_0_0j2
  · exact n4091_0_0j3
  · exact n4091_0_0j4
  · exact n4091_0_0j5
  · exact n4091_0_0j6
  · exact n4091_0_0j7
  · exact n4091_0_0j8
  · exact n4091_0_0j9
  · exact n4091_0_0j10
private theorem n4092_0_0j0 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t0
private theorem n4092_0_0j1 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t1
private theorem n4092_0_0j2 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t2
private theorem n4092_0_0j3 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t3
private theorem n4092_0_0j5 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t5
private theorem n4092_0_0j6 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4092_0_0v (fun _ => activeSpan126) n4092_0_0t6
private theorem n4092_0_0j7 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t7
private theorem n4092_0_0j8 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t8
private theorem n4092_0_0j9 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4092_0_0v (by simp) n4092_0_0t9
private theorem n4092_0_0j4 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4092_valid endpointValue4093_valid endpointPass4092_4
private theorem n4092_0_0j10 : SpanFeatureComponent (atomOwner ⟨4092,by decide⟩) 126 (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) (⟨448913519,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4092_valid endpointValue4093_valid endpointPass4092_10
theorem atomReplay4092 : Numerics.SpanFeatureBounds (atomOwner ⟨4092,by decide⟩) (atomSpan ⟨4092,by decide⟩) (atomLeft ⟨4092,by decide⟩) (atomRight ⟨4092,by decide⟩) := by
  have hs : atomSpan ⟨4092,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4092,by decide⟩ = (⟨1064079167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4092,by decide⟩ = (⟨448913519,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4092_0_0j0
  · exact n4092_0_0j1
  · exact n4092_0_0j2
  · exact n4092_0_0j3
  · exact n4092_0_0j4
  · exact n4092_0_0j5
  · exact n4092_0_0j6
  · exact n4092_0_0j7
  · exact n4092_0_0j8
  · exact n4092_0_0j9
  · exact n4092_0_0j10
private theorem n4093_0_0j0 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t0
private theorem n4093_0_0j1 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t1
private theorem n4093_0_0j2 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t2
private theorem n4093_0_0j3 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t3
private theorem n4093_0_0j5 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t5
private theorem n4093_0_0j6 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4093_0_0v (fun _ => activeSpan126) n4093_0_0t6
private theorem n4093_0_0j7 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t7
private theorem n4093_0_0j8 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t8
private theorem n4093_0_0j9 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4093_0_0v (by simp) n4093_0_0t9
private theorem n4093_0_0j4 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4093_valid endpointValue4094_valid endpointPass4093_4
private theorem n4093_0_0j10 : SpanFeatureComponent (atomOwner ⟨4093,by decide⟩) 126 (⟨448913519,707788800,by decide,by decide⟩ : ℚ) (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4093_valid endpointValue4094_valid endpointPass4093_10
theorem atomReplay4093 : Numerics.SpanFeatureBounds (atomOwner ⟨4093,by decide⟩) (atomSpan ⟨4093,by decide⟩) (atomLeft ⟨4093,by decide⟩) (atomRight ⟨4093,by decide⟩) := by
  have hs : atomSpan ⟨4093,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4093,by decide⟩ = (⟨448913519,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4093,by decide⟩ = (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4093_0_0j0
  · exact n4093_0_0j1
  · exact n4093_0_0j2
  · exact n4093_0_0j3
  · exact n4093_0_0j4
  · exact n4093_0_0j5
  · exact n4093_0_0j6
  · exact n4093_0_0j7
  · exact n4093_0_0j8
  · exact n4093_0_0j9
  · exact n4093_0_0j10
private theorem n4094_0_0j0 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t0
private theorem n4094_0_0j1 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t1
private theorem n4094_0_0j2 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t2
private theorem n4094_0_0j3 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t3
private theorem n4094_0_0j5 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t5
private theorem n4094_0_0j6 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4094_0_0v (fun _ => activeSpan126) n4094_0_0t6
private theorem n4094_0_0j7 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t7
private theorem n4094_0_0j8 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t8
private theorem n4094_0_0j9 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4094_0_0v (by simp) n4094_0_0t9
private theorem n4094_0_0j4 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4094_valid endpointValue4095_valid endpointPass4094_4
private theorem n4094_0_0j10 : SpanFeatureComponent (atomOwner ⟨4094,by decide⟩) 126 (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) (⟨133014431,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4094_valid endpointValue4095_valid endpointPass4094_10
theorem atomReplay4094 : Numerics.SpanFeatureBounds (atomOwner ⟨4094,by decide⟩) (atomSpan ⟨4094,by decide⟩) (atomLeft ⟨4094,by decide⟩) (atomRight ⟨4094,by decide⟩) := by
  have hs : atomSpan ⟨4094,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4094,by decide⟩ = (⟨28730791747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4094,by decide⟩ = (⟨133014431,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4094_0_0j0
  · exact n4094_0_0j1
  · exact n4094_0_0j2
  · exact n4094_0_0j3
  · exact n4094_0_0j4
  · exact n4094_0_0j5
  · exact n4094_0_0j6
  · exact n4094_0_0j7
  · exact n4094_0_0j8
  · exact n4094_0_0j9
  · exact n4094_0_0j10
private theorem n4095_0_0j0 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t0
private theorem n4095_0_0j1 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t1
private theorem n4095_0_0j2 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t2
private theorem n4095_0_0j3 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t3
private theorem n4095_0_0j5 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t5
private theorem n4095_0_0j6 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4095_0_0v (fun _ => activeSpan126) n4095_0_0t6
private theorem n4095_0_0j7 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t7
private theorem n4095_0_0j8 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t8
private theorem n4095_0_0j9 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4095_0_0v (by simp) n4095_0_0t9
private theorem n4095_0_0j4 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4095_valid endpointValue4096_valid endpointPass4095_4
private theorem n4095_0_0j10 : SpanFeatureComponent (atomOwner ⟨4095,by decide⟩) 126 (⟨133014431,209715200,by decide,by decide⟩ : ℚ) (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4095_valid endpointValue4096_valid endpointPass4095_10
theorem atomReplay4095 : Numerics.SpanFeatureBounds (atomOwner ⟨4095,by decide⟩) (atomSpan ⟨4095,by decide⟩) (atomLeft ⟨4095,by decide⟩) (atomRight ⟨4095,by decide⟩) := by
  have hs : atomSpan ⟨4095,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4095,by decide⟩ = (⟨133014431,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4095,by decide⟩ = (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4095_0_0j0
  · exact n4095_0_0j1
  · exact n4095_0_0j2
  · exact n4095_0_0j3
  · exact n4095_0_0j4
  · exact n4095_0_0j5
  · exact n4095_0_0j6
  · exact n4095_0_0j7
  · exact n4095_0_0j8
  · exact n4095_0_0j9
  · exact n4095_0_0j10

theorem replayPart127 : CoversIndices AtomReplayed 4064 4096 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4064 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4064
  · intro h
    exact atomReplay4065
  · intro h
    exact atomReplay4066
  · intro h
    exact atomReplay4067
  · intro h
    exact atomReplay4068
  · intro h
    exact atomReplay4069
  · intro h
    exact atomReplay4070
  · intro h
    exact atomReplay4071
  · intro h
    exact atomReplay4072
  · intro h
    exact atomReplay4073
  · intro h
    exact atomReplay4074
  · intro h
    exact atomReplay4075
  · intro h
    exact atomReplay4076
  · intro h
    exact atomReplay4077
  · intro h
    exact atomReplay4078
  · intro h
    exact atomReplay4079
  · intro h
    exact atomReplay4080
  · intro h
    exact atomReplay4081
  · intro h
    exact atomReplay4082
  · intro h
    exact atomReplay4083
  · intro h
    exact atomReplay4084
  · intro h
    exact atomReplay4085
  · intro h
    exact atomReplay4086
  · intro h
    exact atomReplay4087
  · intro h
    exact atomReplay4088
  · intro h
    exact atomReplay4089
  · intro h
    exact atomReplay4090
  · intro h
    exact atomReplay4091
  · intro h
    exact atomReplay4092
  · intro h
    exact atomReplay4093
  · intro h
    exact atomReplay4094
  · intro h
    exact atomReplay4095
end Frankl.CertificateFeature
