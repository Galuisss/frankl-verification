import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part131
import Frankl.CertificateFeatureReplay.Part129
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4192_0_0j0 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t0
private theorem n4192_0_0j1 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t1
private theorem n4192_0_0j2 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t2
private theorem n4192_0_0j3 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t3
private theorem n4192_0_0j5 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t5
private theorem n4192_0_0j6 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4192_0_0v (fun _ => activeSpan126) n4192_0_0t6
private theorem n4192_0_0j7 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t7
private theorem n4192_0_0j8 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t8
private theorem n4192_0_0j9 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4192_0_0v (by simp) n4192_0_0t9
private theorem n4192_0_0j4 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4192_valid endpointValue4193_valid endpointPass4192_4
private theorem n4192_0_0j10 : SpanFeatureComponent (atomOwner ⟨4192,by decide⟩) 126 (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) (⟨56164643,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4192_valid endpointValue4193_valid endpointPass4192_10
theorem atomReplay4192 : Numerics.SpanFeatureBounds (atomOwner ⟨4192,by decide⟩) (atomSpan ⟨4192,by decide⟩) (atomLeft ⟨4192,by decide⟩) (atomRight ⟨4192,by decide⟩) := by
  have hs : atomSpan ⟨4192,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4192,by decide⟩ = (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4192,by decide⟩ = (⟨56164643,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4192_0_0j0
  · exact n4192_0_0j1
  · exact n4192_0_0j2
  · exact n4192_0_0j3
  · exact n4192_0_0j4
  · exact n4192_0_0j5
  · exact n4192_0_0j6
  · exact n4192_0_0j7
  · exact n4192_0_0j8
  · exact n4192_0_0j9
  · exact n4192_0_0j10
private theorem n4193_0_0j0 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t0
private theorem n4193_0_0j1 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t1
private theorem n4193_0_0j2 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t2
private theorem n4193_0_0j3 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t3
private theorem n4193_0_0j5 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t5
private theorem n4193_0_0j6 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4193_0_0v (fun _ => activeSpan126) n4193_0_0t6
private theorem n4193_0_0j7 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t7
private theorem n4193_0_0j8 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t8
private theorem n4193_0_0j9 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4193_0_0v (by simp) n4193_0_0t9
private theorem n4193_0_0j4 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4193_valid endpointValue4194_valid endpointPass4193_4
private theorem n4193_0_0j10 : SpanFeatureComponent (atomOwner ⟨4193,by decide⟩) 126 (⟨56164643,88473600,by decide,by decide⟩ : ℚ) (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4193_valid endpointValue4194_valid endpointPass4193_10
theorem atomReplay4193 : Numerics.SpanFeatureBounds (atomOwner ⟨4193,by decide⟩) (atomSpan ⟨4193,by decide⟩) (atomLeft ⟨4193,by decide⟩) (atomRight ⟨4193,by decide⟩) := by
  have hs : atomSpan ⟨4193,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4193,by decide⟩ = (⟨56164643,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4193,by decide⟩ = (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4193_0_0j0
  · exact n4193_0_0j1
  · exact n4193_0_0j2
  · exact n4193_0_0j3
  · exact n4193_0_0j4
  · exact n4193_0_0j5
  · exact n4193_0_0j6
  · exact n4193_0_0j7
  · exact n4193_0_0j8
  · exact n4193_0_0j9
  · exact n4193_0_0j10
private theorem n4194_0_0j0 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t0
private theorem n4194_0_0j1 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t1
private theorem n4194_0_0j2 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t2
private theorem n4194_0_0j3 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t3
private theorem n4194_0_0j5 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t5
private theorem n4194_0_0j6 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4194_0_0v (fun _ => activeSpan126) n4194_0_0t6
private theorem n4194_0_0j7 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t7
private theorem n4194_0_0j8 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t8
private theorem n4194_0_0j9 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4194_0_0v (by simp) n4194_0_0t9
private theorem n4194_0_0j4 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4194_valid endpointValue4195_valid endpointPass4194_4
private theorem n4194_0_0j10 : SpanFeatureComponent (atomOwner ⟨4194,by decide⟩) 126 (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4194_valid endpointValue4195_valid endpointPass4194_10
theorem atomReplay4194 : Numerics.SpanFeatureBounds (atomOwner ⟨4194,by decide⟩) (atomSpan ⟨4194,by decide⟩) (atomLeft ⟨4194,by decide⟩) (atomRight ⟨4194,by decide⟩) := by
  have hs : atomSpan ⟨4194,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4194,by decide⟩ = (⟨1065054661,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4194,by decide⟩ = (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4194_0_0j0
  · exact n4194_0_0j1
  · exact n4194_0_0j2
  · exact n4194_0_0j3
  · exact n4194_0_0j4
  · exact n4194_0_0j5
  · exact n4194_0_0j6
  · exact n4194_0_0j7
  · exact n4194_0_0j8
  · exact n4194_0_0j9
  · exact n4194_0_0j10
private theorem n4195_0_0j0 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t0
private theorem n4195_0_0j1 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t1
private theorem n4195_0_0j2 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t2
private theorem n4195_0_0j3 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t3
private theorem n4195_0_0j5 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t5
private theorem n4195_0_0j6 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4195_0_0v (fun _ => activeSpan126) n4195_0_0t6
private theorem n4195_0_0j7 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t7
private theorem n4195_0_0j8 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t8
private theorem n4195_0_0j9 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4195_0_0v (by simp) n4195_0_0t9
private theorem n4195_0_0j4 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4195_valid endpointValue4196_valid endpointPass4195_4
private theorem n4195_0_0j10 : SpanFeatureComponent (atomOwner ⟨4195,by decide⟩) 126 (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4195_valid endpointValue4196_valid endpointPass4195_10
theorem atomReplay4195 : Numerics.SpanFeatureBounds (atomOwner ⟨4195,by decide⟩) (atomSpan ⟨4195,by decide⟩) (atomLeft ⟨4195,by decide⟩) (atomRight ⟨4195,by decide⟩) := by
  have hs : atomSpan ⟨4195,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4195,by decide⟩ = (⟨3594581587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4195,by decide⟩ = (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4195_0_0j0
  · exact n4195_0_0j1
  · exact n4195_0_0j2
  · exact n4195_0_0j3
  · exact n4195_0_0j4
  · exact n4195_0_0j5
  · exact n4195_0_0j6
  · exact n4195_0_0j7
  · exact n4195_0_0j8
  · exact n4195_0_0j9
  · exact n4195_0_0j10
private theorem n4196_0_0j0 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t0
private theorem n4196_0_0j1 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t1
private theorem n4196_0_0j2 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t2
private theorem n4196_0_0j3 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t3
private theorem n4196_0_0j5 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t5
private theorem n4196_0_0j6 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4196_0_0v (fun _ => activeSpan126) n4196_0_0t6
private theorem n4196_0_0j7 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t7
private theorem n4196_0_0j8 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t8
private theorem n4196_0_0j9 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4196_0_0v (by simp) n4196_0_0t9
private theorem n4196_0_0j4 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4196_valid endpointValue4197_valid endpointPass4196_4
private theorem n4196_0_0j10 : SpanFeatureComponent (atomOwner ⟨4196,by decide⟩) 126 (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) (⟨16641783,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4196_valid endpointValue4197_valid endpointPass4196_10
theorem atomReplay4196 : Numerics.SpanFeatureBounds (atomOwner ⟨4196,by decide⟩) (atomSpan ⟨4196,by decide⟩) (atomLeft ⟨4196,by decide⟩) (atomRight ⟨4196,by decide⟩) := by
  have hs : atomSpan ⟨4196,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4196,by decide⟩ = (⟨28756827757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4196,by decide⟩ = (⟨16641783,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4196_0_0j0
  · exact n4196_0_0j1
  · exact n4196_0_0j2
  · exact n4196_0_0j3
  · exact n4196_0_0j4
  · exact n4196_0_0j5
  · exact n4196_0_0j6
  · exact n4196_0_0j7
  · exact n4196_0_0j8
  · exact n4196_0_0j9
  · exact n4196_0_0j10
private theorem n4197_0_0j0 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t0
private theorem n4197_0_0j1 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t1
private theorem n4197_0_0j2 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t2
private theorem n4197_0_0j3 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t3
private theorem n4197_0_0j5 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t5
private theorem n4197_0_0j6 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4197_0_0v (fun _ => activeSpan126) n4197_0_0t6
private theorem n4197_0_0j7 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t7
private theorem n4197_0_0j8 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t8
private theorem n4197_0_0j9 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4197_0_0v (by simp) n4197_0_0t9
private theorem n4197_0_0j4 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4197_valid endpointValue4198_valid endpointPass4197_4
private theorem n4197_0_0j10 : SpanFeatureComponent (atomOwner ⟨4197,by decide⟩) 126 (⟨16641783,26214400,by decide,by decide⟩ : ℚ) (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4197_valid endpointValue4198_valid endpointPass4197_10
theorem atomReplay4197 : Numerics.SpanFeatureBounds (atomOwner ⟨4197,by decide⟩) (atomSpan ⟨4197,by decide⟩) (atomLeft ⟨4197,by decide⟩) (atomRight ⟨4197,by decide⟩) := by
  have hs : atomSpan ⟨4197,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4197,by decide⟩ = (⟨16641783,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4197,by decide⟩ = (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4197_0_0j0
  · exact n4197_0_0j1
  · exact n4197_0_0j2
  · exact n4197_0_0j3
  · exact n4197_0_0j4
  · exact n4197_0_0j5
  · exact n4197_0_0j6
  · exact n4197_0_0j7
  · exact n4197_0_0j8
  · exact n4197_0_0j9
  · exact n4197_0_0j10
private theorem n4198_0_0j0 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t0
private theorem n4198_0_0j1 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t1
private theorem n4198_0_0j2 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t2
private theorem n4198_0_0j3 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t3
private theorem n4198_0_0j5 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t5
private theorem n4198_0_0j6 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4198_0_0v (fun _ => activeSpan126) n4198_0_0t6
private theorem n4198_0_0j7 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t7
private theorem n4198_0_0j8 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t8
private theorem n4198_0_0j9 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4198_0_0v (by simp) n4198_0_0t9
private theorem n4198_0_0j4 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4198_valid endpointValue4199_valid endpointPass4198_4
private theorem n4198_0_0j10 : SpanFeatureComponent (atomOwner ⟨4198,by decide⟩) 126 (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4198_valid endpointValue4199_valid endpointPass4198_10
theorem atomReplay4198 : Numerics.SpanFeatureBounds (atomOwner ⟨4198,by decide⟩) (atomSpan ⟨4198,by decide⟩) (atomLeft ⟨4198,by decide⟩) (atomRight ⟨4198,by decide⟩) := by
  have hs : atomSpan ⟨4198,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4198,by decide⟩ = (⟨28757172491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4198,by decide⟩ = (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4198_0_0j0
  · exact n4198_0_0j1
  · exact n4198_0_0j2
  · exact n4198_0_0j3
  · exact n4198_0_0j4
  · exact n4198_0_0j5
  · exact n4198_0_0j6
  · exact n4198_0_0j7
  · exact n4198_0_0j8
  · exact n4198_0_0j9
  · exact n4198_0_0j10
private theorem n4199_0_0j0 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t0
private theorem n4199_0_0j1 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t1
private theorem n4199_0_0j2 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t2
private theorem n4199_0_0j3 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t3
private theorem n4199_0_0j5 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t5
private theorem n4199_0_0j6 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4199_0_0v (fun _ => activeSpan126) n4199_0_0t6
private theorem n4199_0_0j7 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t7
private theorem n4199_0_0j8 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t8
private theorem n4199_0_0j9 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4199_0_0v (by simp) n4199_0_0t9
private theorem n4199_0_0j4 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4199_valid endpointValue4200_valid endpointPass4199_4
private theorem n4199_0_0j10 : SpanFeatureComponent (atomOwner ⟨4199,by decide⟩) 126 (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4199_valid endpointValue4200_valid endpointPass4199_10
theorem atomReplay4199 : Numerics.SpanFeatureBounds (atomOwner ⟨4199,by decide⟩) (atomSpan ⟨4199,by decide⟩) (atomLeft ⟨4199,by decide⟩) (atomRight ⟨4199,by decide⟩) := by
  have hs : atomSpan ⟨4199,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4199,by decide⟩ = (⟨3594667769,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4199,by decide⟩ = (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4199_0_0j0
  · exact n4199_0_0j1
  · exact n4199_0_0j2
  · exact n4199_0_0j3
  · exact n4199_0_0j4
  · exact n4199_0_0j5
  · exact n4199_0_0j6
  · exact n4199_0_0j7
  · exact n4199_0_0j8
  · exact n4199_0_0j9
  · exact n4199_0_0j10
private theorem n4200_0_0j0 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t0
private theorem n4200_0_0j1 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t1
private theorem n4200_0_0j2 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t2
private theorem n4200_0_0j3 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t3
private theorem n4200_0_0j5 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t5
private theorem n4200_0_0j6 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4200_0_0v (fun _ => activeSpan126) n4200_0_0t6
private theorem n4200_0_0j7 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t7
private theorem n4200_0_0j8 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t8
private theorem n4200_0_0j9 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4200_0_0v (by simp) n4200_0_0t9
private theorem n4200_0_0j4 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4200_valid endpointValue4201_valid endpointPass4200_4
private theorem n4200_0_0j10 : SpanFeatureComponent (atomOwner ⟨4200,by decide⟩) 126 (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) (⟨7020917,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4200_valid endpointValue4201_valid endpointPass4200_10
theorem atomReplay4200 : Numerics.SpanFeatureBounds (atomOwner ⟨4200,by decide⟩) (atomSpan ⟨4200,by decide⟩) (atomLeft ⟨4200,by decide⟩) (atomRight ⟨4200,by decide⟩) := by
  have hs : atomSpan ⟨4200,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4200,by decide⟩ = (⟨1065092963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4200,by decide⟩ = (⟨7020917,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4200_0_0j0
  · exact n4200_0_0j1
  · exact n4200_0_0j2
  · exact n4200_0_0j3
  · exact n4200_0_0j4
  · exact n4200_0_0j5
  · exact n4200_0_0j6
  · exact n4200_0_0j7
  · exact n4200_0_0j8
  · exact n4200_0_0j9
  · exact n4200_0_0j10
private theorem n4201_0_0j0 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t0
private theorem n4201_0_0j1 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t1
private theorem n4201_0_0j2 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t2
private theorem n4201_0_0j3 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t3
private theorem n4201_0_0j5 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t5
private theorem n4201_0_0j6 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4201_0_0v (fun _ => activeSpan126) n4201_0_0t6
private theorem n4201_0_0j7 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t7
private theorem n4201_0_0j8 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t8
private theorem n4201_0_0j9 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4201_0_0v (by simp) n4201_0_0t9
private theorem n4201_0_0j4 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4201_valid endpointValue4202_valid endpointPass4201_4
private theorem n4201_0_0j10 : SpanFeatureComponent (atomOwner ⟨4201,by decide⟩) 126 (⟨7020917,11059200,by decide,by decide⟩ : ℚ) (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4201_valid endpointValue4202_valid endpointPass4201_10
theorem atomReplay4201 : Numerics.SpanFeatureBounds (atomOwner ⟨4201,by decide⟩) (atomSpan ⟨4201,by decide⟩) (atomLeft ⟨4201,by decide⟩) (atomRight ⟨4201,by decide⟩) := by
  have hs : atomSpan ⟨4201,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4201,by decide⟩ = (⟨7020917,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4201,by decide⟩ = (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4201_0_0j0
  · exact n4201_0_0j1
  · exact n4201_0_0j2
  · exact n4201_0_0j3
  · exact n4201_0_0j4
  · exact n4201_0_0j5
  · exact n4201_0_0j6
  · exact n4201_0_0j7
  · exact n4201_0_0j8
  · exact n4201_0_0j9
  · exact n4201_0_0j10
private theorem n4202_0_0j0 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t0
private theorem n4202_0_0j1 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t1
private theorem n4202_0_0j2 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t2
private theorem n4202_0_0j3 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t3
private theorem n4202_0_0j5 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t5
private theorem n4202_0_0j6 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4202_0_0v (fun _ => activeSpan126) n4202_0_0t6
private theorem n4202_0_0j7 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t7
private theorem n4202_0_0j8 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t8
private theorem n4202_0_0j9 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4202_0_0v (by simp) n4202_0_0t9
private theorem n4202_0_0j4 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4202_valid endpointValue4203_valid endpointPass4202_4
private theorem n4202_0_0j10 : SpanFeatureComponent (atomOwner ⟨4202,by decide⟩) 126 (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) (⟨133138901,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4202_valid endpointValue4203_valid endpointPass4202_10
theorem atomReplay4202 : Numerics.SpanFeatureBounds (atomOwner ⟨4202,by decide⟩) (atomSpan ⟨4202,by decide⟩) (atomLeft ⟨4202,by decide⟩) (atomRight ⟨4202,by decide⟩) := by
  have hs : atomSpan ⟨4202,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4202,by decide⟩ = (⟨28757840239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4202,by decide⟩ = (⟨133138901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4202_0_0j0
  · exact n4202_0_0j1
  · exact n4202_0_0j2
  · exact n4202_0_0j3
  · exact n4202_0_0j4
  · exact n4202_0_0j5
  · exact n4202_0_0j6
  · exact n4202_0_0j7
  · exact n4202_0_0j8
  · exact n4202_0_0j9
  · exact n4202_0_0j10
private theorem n4203_0_0j0 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t0
private theorem n4203_0_0j1 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t1
private theorem n4203_0_0j2 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t2
private theorem n4203_0_0j3 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t3
private theorem n4203_0_0j5 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t5
private theorem n4203_0_0j6 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4203_0_0v (fun _ => activeSpan126) n4203_0_0t6
private theorem n4203_0_0j7 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t7
private theorem n4203_0_0j8 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t8
private theorem n4203_0_0j9 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4203_0_0v (by simp) n4203_0_0t9
private theorem n4203_0_0j4 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4203_valid endpointValue4204_valid endpointPass4203_4
private theorem n4203_0_0j10 : SpanFeatureComponent (atomOwner ⟨4203,by decide⟩) 126 (⟨133138901,209715200,by decide,by decide⟩ : ℚ) (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4203_valid endpointValue4204_valid endpointPass4203_10
theorem atomReplay4203 : Numerics.SpanFeatureBounds (atomOwner ⟨4203,by decide⟩) (atomSpan ⟨4203,by decide⟩) (atomLeft ⟨4203,by decide⟩) (atomRight ⟨4203,by decide⟩) := by
  have hs : atomSpan ⟨4203,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4203,by decide⟩ = (⟨133138901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4203,by decide⟩ = (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4203_0_0j0
  · exact n4203_0_0j1
  · exact n4203_0_0j2
  · exact n4203_0_0j3
  · exact n4203_0_0j4
  · exact n4203_0_0j5
  · exact n4203_0_0j6
  · exact n4203_0_0j7
  · exact n4203_0_0j8
  · exact n4203_0_0j9
  · exact n4203_0_0j10
private theorem n4204_0_0j0 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t0
private theorem n4204_0_0j1 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t1
private theorem n4204_0_0j2 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t2
private theorem n4204_0_0j3 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t3
private theorem n4204_0_0j5 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t5
private theorem n4204_0_0j6 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4204_0_0v (fun _ => activeSpan126) n4204_0_0t6
private theorem n4204_0_0j7 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t7
private theorem n4204_0_0j8 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t8
private theorem n4204_0_0j9 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4204_0_0v (by simp) n4204_0_0t9
private theorem n4204_0_0j4 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4204_valid endpointValue4205_valid endpointPass4204_4
private theorem n4204_0_0j10 : SpanFeatureComponent (atomOwner ⟨4204,by decide⟩) 126 (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) (⟨449348779,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4204_valid endpointValue4205_valid endpointPass4204_10
theorem atomReplay4204 : Numerics.SpanFeatureBounds (atomOwner ⟨4204,by decide⟩) (atomSpan ⟨4204,by decide⟩) (atomLeft ⟨4204,by decide⟩) (atomRight ⟨4204,by decide⟩) := by
  have hs : atomSpan ⟨4204,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4204,by decide⟩ = (⟨28758163157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4204,by decide⟩ = (⟨449348779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4204_0_0j0
  · exact n4204_0_0j1
  · exact n4204_0_0j2
  · exact n4204_0_0j3
  · exact n4204_0_0j4
  · exact n4204_0_0j5
  · exact n4204_0_0j6
  · exact n4204_0_0j7
  · exact n4204_0_0j8
  · exact n4204_0_0j9
  · exact n4204_0_0j10
private theorem n4205_0_0j0 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t0
private theorem n4205_0_0j1 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t1
private theorem n4205_0_0j2 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t2
private theorem n4205_0_0j3 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t3
private theorem n4205_0_0j5 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t5
private theorem n4205_0_0j6 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4205_0_0v (fun _ => activeSpan126) n4205_0_0t6
private theorem n4205_0_0j7 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t7
private theorem n4205_0_0j8 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t8
private theorem n4205_0_0j9 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4205_0_0v (by simp) n4205_0_0t9
private theorem n4205_0_0j4 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4205_valid endpointValue4206_valid endpointPass4205_4
private theorem n4205_0_0j10 : SpanFeatureComponent (atomOwner ⟨4205,by decide⟩) 126 (⟨449348779,707788800,by decide,by decide⟩ : ℚ) (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4205_valid endpointValue4206_valid endpointPass4205_10
theorem atomReplay4205 : Numerics.SpanFeatureBounds (atomOwner ⟨4205,by decide⟩) (atomSpan ⟨4205,by decide⟩) (atomLeft ⟨4205,by decide⟩) (atomRight ⟨4205,by decide⟩) := by
  have hs : atomSpan ⟨4205,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4205,by decide⟩ = (⟨449348779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4205,by decide⟩ = (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4205_0_0j0
  · exact n4205_0_0j1
  · exact n4205_0_0j2
  · exact n4205_0_0j3
  · exact n4205_0_0j4
  · exact n4205_0_0j5
  · exact n4205_0_0j6
  · exact n4205_0_0j7
  · exact n4205_0_0j8
  · exact n4205_0_0j9
  · exact n4205_0_0j10
private theorem n4206_0_0j0 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t0
private theorem n4206_0_0j1 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t1
private theorem n4206_0_0j2 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t2
private theorem n4206_0_0j3 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t3
private theorem n4206_0_0j5 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t5
private theorem n4206_0_0j6 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4206_0_0v (fun _ => activeSpan126) n4206_0_0t6
private theorem n4206_0_0j7 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t7
private theorem n4206_0_0j8 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t8
private theorem n4206_0_0j9 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4206_0_0v (by simp) n4206_0_0t9
private theorem n4206_0_0j4 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4206_valid endpointValue4207_valid endpointPass4206_4
private theorem n4206_0_0j10 : SpanFeatureComponent (atomOwner ⟨4206,by decide⟩) 126 (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4206_valid endpointValue4207_valid endpointPass4206_10
theorem atomReplay4206 : Numerics.SpanFeatureBounds (atomOwner ⟨4206,by decide⟩) (atomSpan ⟨4206,by decide⟩) (atomLeft ⟨4206,by decide⟩) (atomRight ⟨4206,by decide⟩) := by
  have hs : atomSpan ⟨4206,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4206,by decide⟩ = (⟨1065128841,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4206,by decide⟩ = (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4206_0_0j0
  · exact n4206_0_0j1
  · exact n4206_0_0j2
  · exact n4206_0_0j3
  · exact n4206_0_0j4
  · exact n4206_0_0j5
  · exact n4206_0_0j6
  · exact n4206_0_0j7
  · exact n4206_0_0j8
  · exact n4206_0_0j9
  · exact n4206_0_0j10
private theorem n4207_0_0j0 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t0
private theorem n4207_0_0j1 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t1
private theorem n4207_0_0j2 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t2
private theorem n4207_0_0j3 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t3
private theorem n4207_0_0j5 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t5
private theorem n4207_0_0j6 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4207_0_0v (fun _ => activeSpan126) n4207_0_0t6
private theorem n4207_0_0j7 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t7
private theorem n4207_0_0j8 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t8
private theorem n4207_0_0j9 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4207_0_0v (by simp) n4207_0_0t9
private theorem n4207_0_0j4 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4207_valid endpointValue4208_valid endpointPass4207_4
private theorem n4207_0_0j10 : SpanFeatureComponent (atomOwner ⟨4207,by decide⟩) 126 (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4207_valid endpointValue4208_valid endpointPass4207_10
theorem atomReplay4207 : Numerics.SpanFeatureBounds (atomOwner ⟨4207,by decide⟩) (atomSpan ⟨4207,by decide⟩) (atomLeft ⟨4207,by decide⟩) (atomRight ⟨4207,by decide⟩) := by
  have hs : atomSpan ⟨4207,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4207,by decide⟩ = (⟨3594829213,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4207,by decide⟩ = (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4207_0_0j0
  · exact n4207_0_0j1
  · exact n4207_0_0j2
  · exact n4207_0_0j3
  · exact n4207_0_0j4
  · exact n4207_0_0j5
  · exact n4207_0_0j6
  · exact n4207_0_0j7
  · exact n4207_0_0j8
  · exact n4207_0_0j9
  · exact n4207_0_0j10
private theorem n4208_0_0j0 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t0
private theorem n4208_0_0j1 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t1
private theorem n4208_0_0j2 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t2
private theorem n4208_0_0j3 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t3
private theorem n4208_0_0j5 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t5
private theorem n4208_0_0j6 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4208_0_0v (fun _ => activeSpan126) n4208_0_0t6
private theorem n4208_0_0j7 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t7
private theorem n4208_0_0j8 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t8
private theorem n4208_0_0j9 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4208_0_0v (by simp) n4208_0_0t9
private theorem n4208_0_0j4 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4208_valid endpointValue4209_valid endpointPass4208_4
private theorem n4208_0_0j10 : SpanFeatureComponent (atomOwner ⟨4208,by decide⟩) 126 (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) (⟨2080363,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4208_valid endpointValue4209_valid endpointPass4208_10
theorem atomReplay4208 : Numerics.SpanFeatureBounds (atomOwner ⟨4208,by decide⟩) (atomSpan ⟨4208,by decide⟩) (atomLeft ⟨4208,by decide⟩) (atomRight ⟨4208,by decide⟩) := by
  have hs : atomSpan ⟨4208,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4208,by decide⟩ = (⟨28758786841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4208,by decide⟩ = (⟨2080363,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4208_0_0j0
  · exact n4208_0_0j1
  · exact n4208_0_0j2
  · exact n4208_0_0j3
  · exact n4208_0_0j4
  · exact n4208_0_0j5
  · exact n4208_0_0j6
  · exact n4208_0_0j7
  · exact n4208_0_0j8
  · exact n4208_0_0j9
  · exact n4208_0_0j10
private theorem n4209_0_0j0 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t0
private theorem n4209_0_0j1 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t1
private theorem n4209_0_0j2 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t2
private theorem n4209_0_0j3 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t3
private theorem n4209_0_0j5 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t5
private theorem n4209_0_0j6 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4209_0_0v (fun _ => activeSpan126) n4209_0_0t6
private theorem n4209_0_0j7 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t7
private theorem n4209_0_0j8 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t8
private theorem n4209_0_0j9 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4209_0_0v (by simp) n4209_0_0t9
private theorem n4209_0_0j4 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4209_valid endpointValue4210_valid endpointPass4209_4
private theorem n4209_0_0j10 : SpanFeatureComponent (atomOwner ⟨4209,by decide⟩) 126 (⟨2080363,3276800,by decide,by decide⟩ : ℚ) (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4209_valid endpointValue4210_valid endpointPass4209_10
theorem atomReplay4209 : Numerics.SpanFeatureBounds (atomOwner ⟨4209,by decide⟩) (atomSpan ⟨4209,by decide⟩) (atomLeft ⟨4209,by decide⟩) (atomRight ⟨4209,by decide⟩) := by
  have hs : atomSpan ⟨4209,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4209,by decide⟩ = (⟨2080363,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4209,by decide⟩ = (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4209_0_0j0
  · exact n4209_0_0j1
  · exact n4209_0_0j2
  · exact n4209_0_0j3
  · exact n4209_0_0j4
  · exact n4209_0_0j5
  · exact n4209_0_0j6
  · exact n4209_0_0j7
  · exact n4209_0_0j8
  · exact n4209_0_0j9
  · exact n4209_0_0j10
private theorem n4210_0_0j0 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t0
private theorem n4210_0_0j1 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t1
private theorem n4210_0_0j2 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t2
private theorem n4210_0_0j3 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t3
private theorem n4210_0_0j5 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t5
private theorem n4210_0_0j6 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4210_0_0v (fun _ => activeSpan126) n4210_0_0t6
private theorem n4210_0_0j7 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t7
private theorem n4210_0_0j8 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t8
private theorem n4210_0_0j9 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4210_0_0v (by simp) n4210_0_0t9
private theorem n4210_0_0j4 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4210_valid endpointValue4211_valid endpointPass4210_4
private theorem n4210_0_0j10 : SpanFeatureComponent (atomOwner ⟨4210,by decide⟩) 126 (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4210_valid endpointValue4211_valid endpointPass4210_10
theorem atomReplay4210 : Numerics.SpanFeatureBounds (atomOwner ⟨4210,by decide⟩) (atomSpan ⟨4210,by decide⟩) (atomLeft ⟨4210,by decide⟩) (atomRight ⟨4210,by decide⟩) := by
  have hs : atomSpan ⟨4210,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4210,by decide⟩ = (⟨28759087511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4210,by decide⟩ = (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4210_0_0j0
  · exact n4210_0_0j1
  · exact n4210_0_0j2
  · exact n4210_0_0j3
  · exact n4210_0_0j4
  · exact n4210_0_0j5
  · exact n4210_0_0j6
  · exact n4210_0_0j7
  · exact n4210_0_0j8
  · exact n4210_0_0j9
  · exact n4210_0_0j10
private theorem n4211_0_0j0 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t0
private theorem n4211_0_0j1 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t1
private theorem n4211_0_0j2 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t2
private theorem n4211_0_0j3 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t3
private theorem n4211_0_0j5 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t5
private theorem n4211_0_0j6 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4211_0_0v (fun _ => activeSpan126) n4211_0_0t6
private theorem n4211_0_0j7 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t7
private theorem n4211_0_0j8 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t8
private theorem n4211_0_0j9 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4211_0_0v (by simp) n4211_0_0t9
private theorem n4211_0_0j4 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4211_valid endpointValue4212_valid endpointPass4211_4
private theorem n4211_0_0j10 : SpanFeatureComponent (atomOwner ⟨4211,by decide⟩) 126 (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4211_valid endpointValue4212_valid endpointPass4211_10
theorem atomReplay4211 : Numerics.SpanFeatureBounds (atomOwner ⟨4211,by decide⟩) (atomSpan ⟨4211,by decide⟩) (atomLeft ⟨4211,by decide⟩) (atomRight ⟨4211,by decide⟩) := by
  have hs : atomSpan ⟨4211,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4211,by decide⟩ = (⟨3594904379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4211,by decide⟩ = (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4211_0_0j0
  · exact n4211_0_0j1
  · exact n4211_0_0j2
  · exact n4211_0_0j3
  · exact n4211_0_0j4
  · exact n4211_0_0j5
  · exact n4211_0_0j6
  · exact n4211_0_0j7
  · exact n4211_0_0j8
  · exact n4211_0_0j9
  · exact n4211_0_0j10
private theorem n4212_0_0j0 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t0
private theorem n4212_0_0j1 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t1
private theorem n4212_0_0j2 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t2
private theorem n4212_0_0j3 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t3
private theorem n4212_0_0j5 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t5
private theorem n4212_0_0j6 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4212_0_0v (fun _ => activeSpan126) n4212_0_0t6
private theorem n4212_0_0j7 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t7
private theorem n4212_0_0j8 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t8
private theorem n4212_0_0j9 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4212_0_0v (by simp) n4212_0_0t9
private theorem n4212_0_0j4 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4212_valid endpointValue4213_valid endpointPass4212_4
private theorem n4212_0_0j10 : SpanFeatureComponent (atomOwner ⟨4212,by decide⟩) 126 (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) (⟨449367569,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4212_valid endpointValue4213_valid endpointPass4212_10
theorem atomReplay4212 : Numerics.SpanFeatureBounds (atomOwner ⟨4212,by decide⟩) (atomSpan ⟨4212,by decide⟩) (atomLeft ⟨4212,by decide⟩) (atomRight ⟨4212,by decide⟩) := by
  have hs : atomSpan ⟨4212,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4212,by decide⟩ = (⟨1065162247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4212,by decide⟩ = (⟨449367569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4212_0_0j0
  · exact n4212_0_0j1
  · exact n4212_0_0j2
  · exact n4212_0_0j3
  · exact n4212_0_0j4
  · exact n4212_0_0j5
  · exact n4212_0_0j6
  · exact n4212_0_0j7
  · exact n4212_0_0j8
  · exact n4212_0_0j9
  · exact n4212_0_0j10
private theorem n4213_0_0j0 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t0
private theorem n4213_0_0j1 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t1
private theorem n4213_0_0j2 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t2
private theorem n4213_0_0j3 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t3
private theorem n4213_0_0j5 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t5
private theorem n4213_0_0j6 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4213_0_0v (fun _ => activeSpan126) n4213_0_0t6
private theorem n4213_0_0j7 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t7
private theorem n4213_0_0j8 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t8
private theorem n4213_0_0j9 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4213_0_0v (by simp) n4213_0_0t9
private theorem n4213_0_0j4 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4213_valid endpointValue4214_valid endpointPass4213_4
private theorem n4213_0_0j10 : SpanFeatureComponent (atomOwner ⟨4213,by decide⟩) 126 (⟨449367569,707788800,by decide,by decide⟩ : ℚ) (⟨133147251,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4213_valid endpointValue4214_valid endpointPass4213_10
theorem atomReplay4213 : Numerics.SpanFeatureBounds (atomOwner ⟨4213,by decide⟩) (atomSpan ⟨4213,by decide⟩) (atomLeft ⟨4213,by decide⟩) (atomRight ⟨4213,by decide⟩) := by
  have hs : atomSpan ⟨4213,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4213,by decide⟩ = (⟨449367569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4213,by decide⟩ = (⟨133147251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4213_0_0j0
  · exact n4213_0_0j1
  · exact n4213_0_0j2
  · exact n4213_0_0j3
  · exact n4213_0_0j4
  · exact n4213_0_0j5
  · exact n4213_0_0j6
  · exact n4213_0_0j7
  · exact n4213_0_0j8
  · exact n4213_0_0j9
  · exact n4213_0_0j10
private theorem n4214_0_0j0 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t0
private theorem n4214_0_0j1 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t1
private theorem n4214_0_0j2 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t2
private theorem n4214_0_0j3 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t3
private theorem n4214_0_0j5 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t5
private theorem n4214_0_0j6 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4214_0_0v (fun _ => activeSpan126) n4214_0_0t6
private theorem n4214_0_0j7 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t7
private theorem n4214_0_0j8 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t8
private theorem n4214_0_0j9 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4214_0_0v (by simp) n4214_0_0t9
private theorem n4214_0_0j4 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4214_valid endpointValue4215_valid endpointPass4214_4
private theorem n4214_0_0j10 : SpanFeatureComponent (atomOwner ⟨4214,by decide⟩) 126 (⟨133147251,209715200,by decide,by decide⟩ : ℚ) (⟨109711,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4214_valid endpointValue4215_valid endpointPass4214_10
theorem atomReplay4214 : Numerics.SpanFeatureBounds (atomOwner ⟨4214,by decide⟩) (atomSpan ⟨4214,by decide⟩) (atomLeft ⟨4214,by decide⟩) (atomRight ⟨4214,by decide⟩) := by
  have hs : atomSpan ⟨4214,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4214,by decide⟩ = (⟨133147251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4214,by decide⟩ = (⟨109711,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4214_0_0j0
  · exact n4214_0_0j1
  · exact n4214_0_0j2
  · exact n4214_0_0j3
  · exact n4214_0_0j4
  · exact n4214_0_0j5
  · exact n4214_0_0j6
  · exact n4214_0_0j7
  · exact n4214_0_0j8
  · exact n4214_0_0j9
  · exact n4214_0_0j10
private theorem n4215_0_0j0 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t0
private theorem n4215_0_0j1 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t1
private theorem n4215_0_0j2 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t2
private theorem n4215_0_0j3 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t3
private theorem n4215_0_0j5 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t5
private theorem n4215_0_0j6 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4215_0_0v (fun _ => activeSpan126) n4215_0_0t6
private theorem n4215_0_0j7 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t7
private theorem n4215_0_0j8 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t8
private theorem n4215_0_0j9 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4215_0_0v (by simp) n4215_0_0t9
private theorem n4215_0_0j4 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4215_valid endpointValue4216_valid endpointPass4215_4
private theorem n4215_0_0j10 : SpanFeatureComponent (atomOwner ⟨4215,by decide⟩) 126 (⟨109711,172800,by decide,by decide⟩ : ℚ) (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4215_valid endpointValue4216_valid endpointPass4215_10
theorem atomReplay4215 : Numerics.SpanFeatureBounds (atomOwner ⟨4215,by decide⟩) (atomSpan ⟨4215,by decide⟩) (atomLeft ⟨4215,by decide⟩) (atomRight ⟨4215,by decide⟩) := by
  have hs : atomSpan ⟨4215,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4215,by decide⟩ = (⟨109711,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4215,by decide⟩ = (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4215_0_0j0
  · exact n4215_0_0j1
  · exact n4215_0_0j2
  · exact n4215_0_0j3
  · exact n4215_0_0j4
  · exact n4215_0_0j5
  · exact n4215_0_0j6
  · exact n4215_0_0j7
  · exact n4215_0_0j8
  · exact n4215_0_0j9
  · exact n4215_0_0j10
private theorem n4216_0_0j0 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t0
private theorem n4216_0_0j1 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t1
private theorem n4216_0_0j2 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t2
private theorem n4216_0_0j3 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t3
private theorem n4216_0_0j5 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t5
private theorem n4216_0_0j6 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4216_0_0v (fun _ => activeSpan126) n4216_0_0t6
private theorem n4216_0_0j7 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t7
private theorem n4216_0_0j8 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t8
private theorem n4216_0_0j9 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4216_0_0v (by simp) n4216_0_0t9
private theorem n4216_0_0j4 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4216_valid endpointValue4217_valid endpointPass4216_4
private theorem n4216_0_0j10 : SpanFeatureComponent (atomOwner ⟨4216,by decide⟩) 126 (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) (⟨16643869,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4216_valid endpointValue4217_valid endpointPass4216_10
theorem atomReplay4216 : Numerics.SpanFeatureBounds (atomOwner ⟨4216,by decide⟩) (atomSpan ⟨4216,by decide⟩) (atomLeft ⟨4216,by decide⟩) (atomRight ⟨4216,by decide⟩) := by
  have hs : atomSpan ⟨4216,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4216,by decide⟩ = (⟨3595043359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4216,by decide⟩ = (⟨16643869,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4216_0_0j0
  · exact n4216_0_0j1
  · exact n4216_0_0j2
  · exact n4216_0_0j3
  · exact n4216_0_0j4
  · exact n4216_0_0j5
  · exact n4216_0_0j6
  · exact n4216_0_0j7
  · exact n4216_0_0j8
  · exact n4216_0_0j9
  · exact n4216_0_0j10
private theorem n4217_0_0j0 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t0
private theorem n4217_0_0j1 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t1
private theorem n4217_0_0j2 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t2
private theorem n4217_0_0j3 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t3
private theorem n4217_0_0j5 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t5
private theorem n4217_0_0j6 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4217_0_0v (fun _ => activeSpan126) n4217_0_0t6
private theorem n4217_0_0j7 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t7
private theorem n4217_0_0j8 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t8
private theorem n4217_0_0j9 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4217_0_0v (by simp) n4217_0_0t9
private theorem n4217_0_0j4 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4217_valid endpointValue4218_valid endpointPass4217_4
private theorem n4217_0_0j10 : SpanFeatureComponent (atomOwner ⟨4217,by decide⟩) 126 (⟨16643869,26214400,by decide,by decide⟩ : ℚ) (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4217_valid endpointValue4218_valid endpointPass4217_10
theorem atomReplay4217 : Numerics.SpanFeatureBounds (atomOwner ⟨4217,by decide⟩) (atomSpan ⟨4217,by decide⟩) (atomLeft ⟨4217,by decide⟩) (atomRight ⟨4217,by decide⟩) := by
  have hs : atomSpan ⟨4217,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4217,by decide⟩ = (⟨16643869,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4217,by decide⟩ = (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4217_0_0j0
  · exact n4217_0_0j1
  · exact n4217_0_0j2
  · exact n4217_0_0j3
  · exact n4217_0_0j4
  · exact n4217_0_0j5
  · exact n4217_0_0j6
  · exact n4217_0_0j7
  · exact n4217_0_0j8
  · exact n4217_0_0j9
  · exact n4217_0_0j10
private theorem n4218_0_0j0 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t0
private theorem n4218_0_0j1 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t1
private theorem n4218_0_0j2 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t2
private theorem n4218_0_0j3 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t3
private theorem n4218_0_0j5 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t5
private theorem n4218_0_0j6 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4218_0_0v (fun _ => activeSpan126) n4218_0_0t6
private theorem n4218_0_0j7 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t7
private theorem n4218_0_0j8 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t8
private theorem n4218_0_0j9 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4218_0_0v (by simp) n4218_0_0t9
private theorem n4218_0_0j4 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4218_valid endpointValue4219_valid endpointPass4218_4
private theorem n4218_0_0j10 : SpanFeatureComponent (atomOwner ⟨4218,by decide⟩) 126 (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) (⟨56174023,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4218_valid endpointValue4219_valid endpointPass4218_10
theorem atomReplay4218 : Numerics.SpanFeatureBounds (atomOwner ⟨4218,by decide⟩) (atomSpan ⟨4218,by decide⟩) (atomLeft ⟨4218,by decide⟩) (atomRight ⟨4218,by decide⟩) := by
  have hs : atomSpan ⟨4218,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4218,by decide⟩ = (⟨3595107077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4218,by decide⟩ = (⟨56174023,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4218_0_0j0
  · exact n4218_0_0j1
  · exact n4218_0_0j2
  · exact n4218_0_0j3
  · exact n4218_0_0j4
  · exact n4218_0_0j5
  · exact n4218_0_0j6
  · exact n4218_0_0j7
  · exact n4218_0_0j8
  · exact n4218_0_0j9
  · exact n4218_0_0j10
private theorem n4219_0_0j0 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t0
private theorem n4219_0_0j1 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t1
private theorem n4219_0_0j2 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t2
private theorem n4219_0_0j3 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t3
private theorem n4219_0_0j5 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t5
private theorem n4219_0_0j6 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4219_0_0v (fun _ => activeSpan126) n4219_0_0t6
private theorem n4219_0_0j7 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t7
private theorem n4219_0_0j8 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t8
private theorem n4219_0_0j9 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4219_0_0v (by simp) n4219_0_0t9
private theorem n4219_0_0j4 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4219_valid endpointValue4220_valid endpointPass4219_4
private theorem n4219_0_0j10 : SpanFeatureComponent (atomOwner ⟨4219,by decide⟩) 126 (⟨56174023,88473600,by decide,by decide⟩ : ℚ) (⟨133154329,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4219_valid endpointValue4220_valid endpointPass4219_10
theorem atomReplay4219 : Numerics.SpanFeatureBounds (atomOwner ⟨4219,by decide⟩) (atomSpan ⟨4219,by decide⟩) (atomLeft ⟨4219,by decide⟩) (atomRight ⟨4219,by decide⟩) := by
  have hs : atomSpan ⟨4219,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4219,by decide⟩ = (⟨56174023,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4219,by decide⟩ = (⟨133154329,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4219_0_0j0
  · exact n4219_0_0j1
  · exact n4219_0_0j2
  · exact n4219_0_0j3
  · exact n4219_0_0j4
  · exact n4219_0_0j5
  · exact n4219_0_0j6
  · exact n4219_0_0j7
  · exact n4219_0_0j8
  · exact n4219_0_0j9
  · exact n4219_0_0j10
private theorem n4220_0_0j0 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t0
private theorem n4220_0_0j1 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t1
private theorem n4220_0_0j2 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t2
private theorem n4220_0_0j3 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t3
private theorem n4220_0_0j5 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t5
private theorem n4220_0_0j6 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4220_0_0v (fun _ => activeSpan126) n4220_0_0t6
private theorem n4220_0_0j7 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t7
private theorem n4220_0_0j8 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t8
private theorem n4220_0_0j9 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4220_0_0v (by simp) n4220_0_0t9
private theorem n4220_0_0j4 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4220_valid endpointValue4221_valid endpointPass4220_4
private theorem n4220_0_0j10 : SpanFeatureComponent (atomOwner ⟨4220,by decide⟩) 126 (⟨133154329,209715200,by decide,by decide⟩ : ℚ) (⟨449399413,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4220_valid endpointValue4221_valid endpointPass4220_10
theorem atomReplay4220 : Numerics.SpanFeatureBounds (atomOwner ⟨4220,by decide⟩) (atomSpan ⟨4220,by decide⟩) (atomLeft ⟨4220,by decide⟩) (atomRight ⟨4220,by decide⟩) := by
  have hs : atomSpan ⟨4220,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4220,by decide⟩ = (⟨133154329,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4220,by decide⟩ = (⟨449399413,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4220_0_0j0
  · exact n4220_0_0j1
  · exact n4220_0_0j2
  · exact n4220_0_0j3
  · exact n4220_0_0j4
  · exact n4220_0_0j5
  · exact n4220_0_0j6
  · exact n4220_0_0j7
  · exact n4220_0_0j8
  · exact n4220_0_0j9
  · exact n4220_0_0j10
private theorem n4221_0_0j0 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t0
private theorem n4221_0_0j1 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t1
private theorem n4221_0_0j2 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t2
private theorem n4221_0_0j3 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t3
private theorem n4221_0_0j5 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t5
private theorem n4221_0_0j6 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4221_0_0v (fun _ => activeSpan126) n4221_0_0t6
private theorem n4221_0_0j7 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t7
private theorem n4221_0_0j8 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t8
private theorem n4221_0_0j9 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4221_0_0v (by simp) n4221_0_0t9
private theorem n4221_0_0j4 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4221_valid endpointValue4222_valid endpointPass4221_4
private theorem n4221_0_0j10 : SpanFeatureComponent (atomOwner ⟨4221,by decide⟩) 126 (⟨449399413,707788800,by decide,by decide⟩ : ℚ) (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4221_valid endpointValue4222_valid endpointPass4221_10
theorem atomReplay4221 : Numerics.SpanFeatureBounds (atomOwner ⟨4221,by decide⟩) (atomSpan ⟨4221,by decide⟩) (atomLeft ⟨4221,by decide⟩) (atomRight ⟨4221,by decide⟩) := by
  have hs : atomSpan ⟨4221,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4221,by decide⟩ = (⟨449399413,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4221,by decide⟩ = (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4221_0_0j0
  · exact n4221_0_0j1
  · exact n4221_0_0j2
  · exact n4221_0_0j3
  · exact n4221_0_0j4
  · exact n4221_0_0j5
  · exact n4221_0_0j6
  · exact n4221_0_0j7
  · exact n4221_0_0j8
  · exact n4221_0_0j9
  · exact n4221_0_0j10
private theorem n4222_0_0j0 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t0
private theorem n4222_0_0j1 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t1
private theorem n4222_0_0j2 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t2
private theorem n4222_0_0j3 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t3
private theorem n4222_0_0j5 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t5
private theorem n4222_0_0j6 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4222_0_0v (fun _ => activeSpan126) n4222_0_0t6
private theorem n4222_0_0j7 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t7
private theorem n4222_0_0j8 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t8
private theorem n4222_0_0j9 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4222_0_0v (by simp) n4222_0_0t9
private theorem n4222_0_0j4 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4222_valid endpointValue4223_valid endpointPass4222_4
private theorem n4222_0_0j10 : SpanFeatureComponent (atomOwner ⟨4222,by decide⟩) 126 (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) (⟨260073,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4222_valid endpointValue4223_valid endpointPass4222_10
theorem atomReplay4222 : Numerics.SpanFeatureBounds (atomOwner ⟨4222,by decide⟩) (atomSpan ⟨4222,by decide⟩) (atomLeft ⟨4222,by decide⟩) (atomRight ⟨4222,by decide⟩) := by
  have hs : atomSpan ⟨4222,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4222,by decide⟩ = (⟨3595222729,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4222,by decide⟩ = (⟨260073,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4222_0_0j0
  · exact n4222_0_0j1
  · exact n4222_0_0j2
  · exact n4222_0_0j3
  · exact n4222_0_0j4
  · exact n4222_0_0j5
  · exact n4222_0_0j6
  · exact n4222_0_0j7
  · exact n4222_0_0j8
  · exact n4222_0_0j9
  · exact n4222_0_0j10
private theorem n4223_0_0j0 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t0
private theorem n4223_0_0j1 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t1
private theorem n4223_0_0j2 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t2
private theorem n4223_0_0j3 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t3
private theorem n4223_0_0j5 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t5
private theorem n4223_0_0j6 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4223_0_0v (fun _ => activeSpan126) n4223_0_0t6
private theorem n4223_0_0j7 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t7
private theorem n4223_0_0j8 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t8
private theorem n4223_0_0j9 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4223_0_0v (by simp) n4223_0_0t9
private theorem n4223_0_0j4 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4223_valid endpointValue4224_valid endpointPass4223_4
private theorem n4223_0_0j10 : SpanFeatureComponent (atomOwner ⟨4223,by decide⟩) 126 (⟨260073,409600,by decide,by decide⟩ : ℚ) (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4223_valid endpointValue4224_valid endpointPass4223_10
theorem atomReplay4223 : Numerics.SpanFeatureBounds (atomOwner ⟨4223,by decide⟩) (atomSpan ⟨4223,by decide⟩) (atomLeft ⟨4223,by decide⟩) (atomRight ⟨4223,by decide⟩) := by
  have hs : atomSpan ⟨4223,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4223,by decide⟩ = (⟨260073,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4223,by decide⟩ = (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4223_0_0j0
  · exact n4223_0_0j1
  · exact n4223_0_0j2
  · exact n4223_0_0j3
  · exact n4223_0_0j4
  · exact n4223_0_0j5
  · exact n4223_0_0j6
  · exact n4223_0_0j7
  · exact n4223_0_0j8
  · exact n4223_0_0j9
  · exact n4223_0_0j10

theorem replayPart131 : CoversIndices AtomReplayed 4192 4224 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4192 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4192
  · intro h
    exact atomReplay4193
  · intro h
    exact atomReplay4194
  · intro h
    exact atomReplay4195
  · intro h
    exact atomReplay4196
  · intro h
    exact atomReplay4197
  · intro h
    exact atomReplay4198
  · intro h
    exact atomReplay4199
  · intro h
    exact atomReplay4200
  · intro h
    exact atomReplay4201
  · intro h
    exact atomReplay4202
  · intro h
    exact atomReplay4203
  · intro h
    exact atomReplay4204
  · intro h
    exact atomReplay4205
  · intro h
    exact atomReplay4206
  · intro h
    exact atomReplay4207
  · intro h
    exact atomReplay4208
  · intro h
    exact atomReplay4209
  · intro h
    exact atomReplay4210
  · intro h
    exact atomReplay4211
  · intro h
    exact atomReplay4212
  · intro h
    exact atomReplay4213
  · intro h
    exact atomReplay4214
  · intro h
    exact atomReplay4215
  · intro h
    exact atomReplay4216
  · intro h
    exact atomReplay4217
  · intro h
    exact atomReplay4218
  · intro h
    exact atomReplay4219
  · intro h
    exact atomReplay4220
  · intro h
    exact atomReplay4221
  · intro h
    exact atomReplay4222
  · intro h
    exact atomReplay4223
end Frankl.CertificateFeature
