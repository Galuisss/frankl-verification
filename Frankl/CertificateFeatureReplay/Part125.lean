import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part125
import Frankl.CertificateFeatureReplay.Part123
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4000_0_0j0 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t0
private theorem n4000_0_0j1 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t1
private theorem n4000_0_0j2 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t2
private theorem n4000_0_0j3 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t3
private theorem n4000_0_0j5 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t5
private theorem n4000_0_0j6 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4000_0_0v (fun _ => activeSpan126) n4000_0_0t6
private theorem n4000_0_0j7 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t7
private theorem n4000_0_0j8 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t8
private theorem n4000_0_0j9 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4000_0_0v (by simp) n4000_0_0t9
private theorem n4000_0_0j4 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4000_valid endpointValue4001_valid endpointPass4000_4
private theorem n4000_0_0j10 : SpanFeatureComponent (atomOwner ⟨4000,by decide⟩) 126 (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) (⟨56047211,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4000_valid endpointValue4001_valid endpointPass4000_10
theorem atomReplay4000 : Numerics.SpanFeatureBounds (atomOwner ⟨4000,by decide⟩) (atomSpan ⟨4000,by decide⟩) (atomLeft ⟨4000,by decide⟩) (atomRight ⟨4000,by decide⟩) := by
  have hs : atomSpan ⟨4000,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4000,by decide⟩ = (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4000,by decide⟩ = (⟨56047211,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4000_0_0j0
  · exact n4000_0_0j1
  · exact n4000_0_0j2
  · exact n4000_0_0j3
  · exact n4000_0_0j4
  · exact n4000_0_0j5
  · exact n4000_0_0j6
  · exact n4000_0_0j7
  · exact n4000_0_0j8
  · exact n4000_0_0j9
  · exact n4000_0_0j10
private theorem n4001_0_0j0 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t0
private theorem n4001_0_0j1 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t1
private theorem n4001_0_0j2 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t2
private theorem n4001_0_0j3 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t3
private theorem n4001_0_0j5 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t5
private theorem n4001_0_0j6 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4001_0_0v (fun _ => activeSpan126) n4001_0_0t6
private theorem n4001_0_0j7 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t7
private theorem n4001_0_0j8 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t8
private theorem n4001_0_0j9 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4001_0_0v (by simp) n4001_0_0t9
private theorem n4001_0_0j4 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4001_valid endpointValue4002_valid endpointPass4001_4
private theorem n4001_0_0j10 : SpanFeatureComponent (atomOwner ⟨4001,by decide⟩) 126 (⟨56047211,88473600,by decide,by decide⟩ : ℚ) (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4001_valid endpointValue4002_valid endpointPass4001_10
theorem atomReplay4001 : Numerics.SpanFeatureBounds (atomOwner ⟨4001,by decide⟩) (atomSpan ⟨4001,by decide⟩) (atomLeft ⟨4001,by decide⟩) (atomRight ⟨4001,by decide⟩) := by
  have hs : atomSpan ⟨4001,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4001,by decide⟩ = (⟨56047211,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4001,by decide⟩ = (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4001_0_0j0
  · exact n4001_0_0j1
  · exact n4001_0_0j2
  · exact n4001_0_0j3
  · exact n4001_0_0j4
  · exact n4001_0_0j5
  · exact n4001_0_0j6
  · exact n4001_0_0j7
  · exact n4001_0_0j8
  · exact n4001_0_0j9
  · exact n4001_0_0j10
private theorem n4002_0_0j0 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t0
private theorem n4002_0_0j1 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t1
private theorem n4002_0_0j2 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t2
private theorem n4002_0_0j3 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t3
private theorem n4002_0_0j5 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t5
private theorem n4002_0_0j6 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4002_0_0v (fun _ => activeSpan126) n4002_0_0t6
private theorem n4002_0_0j7 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t7
private theorem n4002_0_0j8 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t8
private theorem n4002_0_0j9 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4002_0_0v (by simp) n4002_0_0t9
private theorem n4002_0_0j4 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4002_valid endpointValue4003_valid endpointPass4002_4
private theorem n4002_0_0j10 : SpanFeatureComponent (atomOwner ⟨4002,by decide⟩) 126 (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4002_valid endpointValue4003_valid endpointPass4002_10
theorem atomReplay4002 : Numerics.SpanFeatureBounds (atomOwner ⟨4002,by decide⟩) (atomSpan ⟨4002,by decide⟩) (atomLeft ⟨4002,by decide⟩) (atomRight ⟨4002,by decide⟩) := by
  have hs : atomSpan ⟨4002,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4002,by decide⟩ = (⟨1062836357,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4002,by decide⟩ = (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4002_0_0j0
  · exact n4002_0_0j1
  · exact n4002_0_0j2
  · exact n4002_0_0j3
  · exact n4002_0_0j4
  · exact n4002_0_0j5
  · exact n4002_0_0j6
  · exact n4002_0_0j7
  · exact n4002_0_0j8
  · exact n4002_0_0j9
  · exact n4002_0_0j10
private theorem n4003_0_0j0 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t0
private theorem n4003_0_0j1 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t1
private theorem n4003_0_0j2 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t2
private theorem n4003_0_0j3 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t3
private theorem n4003_0_0j5 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t5
private theorem n4003_0_0j6 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4003_0_0v (fun _ => activeSpan126) n4003_0_0t6
private theorem n4003_0_0j7 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t7
private theorem n4003_0_0j8 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t8
private theorem n4003_0_0j9 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4003_0_0v (by simp) n4003_0_0t9
private theorem n4003_0_0j4 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4003_valid endpointValue4004_valid endpointPass4003_4
private theorem n4003_0_0j10 : SpanFeatureComponent (atomOwner ⟨4003,by decide⟩) 126 (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4003_valid endpointValue4004_valid endpointPass4003_10
theorem atomReplay4003 : Numerics.SpanFeatureBounds (atomOwner ⟨4003,by decide⟩) (atomSpan ⟨4003,by decide⟩) (atomLeft ⟨4003,by decide⟩) (atomRight ⟨4003,by decide⟩) := by
  have hs : atomSpan ⟨4003,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4003,by decide⟩ = (⟨3587123827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4003,by decide⟩ = (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4003_0_0j0
  · exact n4003_0_0j1
  · exact n4003_0_0j2
  · exact n4003_0_0j3
  · exact n4003_0_0j4
  · exact n4003_0_0j5
  · exact n4003_0_0j6
  · exact n4003_0_0j7
  · exact n4003_0_0j8
  · exact n4003_0_0j9
  · exact n4003_0_0j10
private theorem n4004_0_0j0 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t0
private theorem n4004_0_0j1 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t1
private theorem n4004_0_0j2 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t2
private theorem n4004_0_0j3 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t3
private theorem n4004_0_0j5 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t5
private theorem n4004_0_0j6 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4004_0_0v (fun _ => activeSpan126) n4004_0_0t6
private theorem n4004_0_0j7 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t7
private theorem n4004_0_0j8 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t8
private theorem n4004_0_0j9 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4004_0_0v (by simp) n4004_0_0t9
private theorem n4004_0_0j4 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4004_valid endpointValue4005_valid endpointPass4004_4
private theorem n4004_0_0j10 : SpanFeatureComponent (atomOwner ⟨4004,by decide⟩) 126 (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) (⟨16607527,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4004_valid endpointValue4005_valid endpointPass4004_10
theorem atomReplay4004 : Numerics.SpanFeatureBounds (atomOwner ⟨4004,by decide⟩) (atomSpan ⟨4004,by decide⟩) (atomLeft ⟨4004,by decide⟩) (atomRight ⟨4004,by decide⟩) := by
  have hs : atomSpan ⟨4004,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4004,by decide⟩ = (⟨28697398957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4004,by decide⟩ = (⟨16607527,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4004_0_0j0
  · exact n4004_0_0j1
  · exact n4004_0_0j2
  · exact n4004_0_0j3
  · exact n4004_0_0j4
  · exact n4004_0_0j5
  · exact n4004_0_0j6
  · exact n4004_0_0j7
  · exact n4004_0_0j8
  · exact n4004_0_0j9
  · exact n4004_0_0j10
private theorem n4005_0_0j0 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t0
private theorem n4005_0_0j1 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t1
private theorem n4005_0_0j2 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t2
private theorem n4005_0_0j3 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t3
private theorem n4005_0_0j5 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t5
private theorem n4005_0_0j6 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4005_0_0v (fun _ => activeSpan126) n4005_0_0t6
private theorem n4005_0_0j7 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t7
private theorem n4005_0_0j8 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t8
private theorem n4005_0_0j9 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4005_0_0v (by simp) n4005_0_0t9
private theorem n4005_0_0j4 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4005_valid endpointValue4006_valid endpointPass4005_4
private theorem n4005_0_0j10 : SpanFeatureComponent (atomOwner ⟨4005,by decide⟩) 126 (⟨16607527,26214400,by decide,by decide⟩ : ℚ) (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4005_valid endpointValue4006_valid endpointPass4005_10
theorem atomReplay4005 : Numerics.SpanFeatureBounds (atomOwner ⟨4005,by decide⟩) (atomSpan ⟨4005,by decide⟩) (atomLeft ⟨4005,by decide⟩) (atomRight ⟨4005,by decide⟩) := by
  have hs : atomSpan ⟨4005,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4005,by decide⟩ = (⟨16607527,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4005,by decide⟩ = (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4005_0_0j0
  · exact n4005_0_0j1
  · exact n4005_0_0j2
  · exact n4005_0_0j3
  · exact n4005_0_0j4
  · exact n4005_0_0j5
  · exact n4005_0_0j6
  · exact n4005_0_0j7
  · exact n4005_0_0j8
  · exact n4005_0_0j9
  · exact n4005_0_0j10
private theorem n4006_0_0j0 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t0
private theorem n4006_0_0j1 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t1
private theorem n4006_0_0j2 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t2
private theorem n4006_0_0j3 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t3
private theorem n4006_0_0j5 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t5
private theorem n4006_0_0j6 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4006_0_0v (fun _ => activeSpan126) n4006_0_0t6
private theorem n4006_0_0j7 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t7
private theorem n4006_0_0j8 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t8
private theorem n4006_0_0j9 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4006_0_0v (by simp) n4006_0_0t9
private theorem n4006_0_0j4 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4006_valid endpointValue4007_valid endpointPass4006_4
private theorem n4006_0_0j10 : SpanFeatureComponent (atomOwner ⟨4006,by decide⟩) 126 (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4006_valid endpointValue4007_valid endpointPass4006_10
theorem atomReplay4006 : Numerics.SpanFeatureBounds (atomOwner ⟨4006,by decide⟩) (atomSpan ⟨4006,by decide⟩) (atomLeft ⟨4006,by decide⟩) (atomRight ⟨4006,by decide⟩) := by
  have hs : atomSpan ⟨4006,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4006,by decide⟩ = (⟨28698213707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4006,by decide⟩ = (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4006_0_0j0
  · exact n4006_0_0j1
  · exact n4006_0_0j2
  · exact n4006_0_0j3
  · exact n4006_0_0j4
  · exact n4006_0_0j5
  · exact n4006_0_0j6
  · exact n4006_0_0j7
  · exact n4006_0_0j8
  · exact n4006_0_0j9
  · exact n4006_0_0j10
private theorem n4007_0_0j0 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t0
private theorem n4007_0_0j1 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t1
private theorem n4007_0_0j2 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t2
private theorem n4007_0_0j3 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t3
private theorem n4007_0_0j5 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t5
private theorem n4007_0_0j6 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4007_0_0v (fun _ => activeSpan126) n4007_0_0t6
private theorem n4007_0_0j7 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t7
private theorem n4007_0_0j8 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t8
private theorem n4007_0_0j9 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4007_0_0v (by simp) n4007_0_0t9
private theorem n4007_0_0j4 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4007_valid endpointValue4008_valid endpointPass4007_4
private theorem n4007_0_0j10 : SpanFeatureComponent (atomOwner ⟨4007,by decide⟩) 126 (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4007_valid endpointValue4008_valid endpointPass4007_10
theorem atomReplay4007 : Numerics.SpanFeatureBounds (atomOwner ⟨4007,by decide⟩) (atomSpan ⟨4007,by decide⟩) (atomLeft ⟨4007,by decide⟩) (atomRight ⟨4007,by decide⟩) := by
  have hs : atomSpan ⟨4007,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4007,by decide⟩ = (⟨3587327513,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4007,by decide⟩ = (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4007_0_0j0
  · exact n4007_0_0j1
  · exact n4007_0_0j2
  · exact n4007_0_0j3
  · exact n4007_0_0j4
  · exact n4007_0_0j5
  · exact n4007_0_0j6
  · exact n4007_0_0j7
  · exact n4007_0_0j8
  · exact n4007_0_0j9
  · exact n4007_0_0j10
private theorem n4008_0_0j0 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t0
private theorem n4008_0_0j1 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t1
private theorem n4008_0_0j2 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t2
private theorem n4008_0_0j3 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t3
private theorem n4008_0_0j5 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t5
private theorem n4008_0_0j6 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4008_0_0v (fun _ => activeSpan126) n4008_0_0t6
private theorem n4008_0_0j7 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t7
private theorem n4008_0_0j8 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t8
private theorem n4008_0_0j9 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4008_0_0v (by simp) n4008_0_0t9
private theorem n4008_0_0j4 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4008_valid endpointValue4009_valid endpointPass4008_4
private theorem n4008_0_0j10 : SpanFeatureComponent (atomOwner ⟨4008,by decide⟩) 126 (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) (⟨7006697,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4008_valid endpointValue4009_valid endpointPass4008_10
theorem atomReplay4008 : Numerics.SpanFeatureBounds (atomOwner ⟨4008,by decide⟩) (atomSpan ⟨4008,by decide⟩) (atomLeft ⟨4008,by decide⟩) (atomRight ⟨4008,by decide⟩) := by
  have hs : atomSpan ⟨4008,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4008,by decide⟩ = (⟨1062926883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4008,by decide⟩ = (⟨7006697,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4008_0_0j0
  · exact n4008_0_0j1
  · exact n4008_0_0j2
  · exact n4008_0_0j3
  · exact n4008_0_0j4
  · exact n4008_0_0j5
  · exact n4008_0_0j6
  · exact n4008_0_0j7
  · exact n4008_0_0j8
  · exact n4008_0_0j9
  · exact n4008_0_0j10
private theorem n4009_0_0j0 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t0
private theorem n4009_0_0j1 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t1
private theorem n4009_0_0j2 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t2
private theorem n4009_0_0j3 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t3
private theorem n4009_0_0j5 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t5
private theorem n4009_0_0j6 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4009_0_0v (fun _ => activeSpan126) n4009_0_0t6
private theorem n4009_0_0j7 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t7
private theorem n4009_0_0j8 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t8
private theorem n4009_0_0j9 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4009_0_0v (by simp) n4009_0_0t9
private theorem n4009_0_0j4 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4009_valid endpointValue4010_valid endpointPass4009_4
private theorem n4009_0_0j10 : SpanFeatureComponent (atomOwner ⟨4009,by decide⟩) 126 (⟨7006697,11059200,by decide,by decide⟩ : ℚ) (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4009_valid endpointValue4010_valid endpointPass4009_10
theorem atomReplay4009 : Numerics.SpanFeatureBounds (atomOwner ⟨4009,by decide⟩) (atomSpan ⟨4009,by decide⟩) (atomLeft ⟨4009,by decide⟩) (atomRight ⟨4009,by decide⟩) := by
  have hs : atomSpan ⟨4009,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4009,by decide⟩ = (⟨7006697,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4009,by decide⟩ = (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4009_0_0j0
  · exact n4009_0_0j1
  · exact n4009_0_0j2
  · exact n4009_0_0j3
  · exact n4009_0_0j4
  · exact n4009_0_0j5
  · exact n4009_0_0j6
  · exact n4009_0_0j7
  · exact n4009_0_0j8
  · exact n4009_0_0j9
  · exact n4009_0_0j10
private theorem n4010_0_0j0 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t0
private theorem n4010_0_0j1 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t1
private theorem n4010_0_0j2 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t2
private theorem n4010_0_0j3 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t3
private theorem n4010_0_0j5 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t5
private theorem n4010_0_0j6 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4010_0_0v (fun _ => activeSpan126) n4010_0_0t6
private theorem n4010_0_0j7 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t7
private theorem n4010_0_0j8 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t8
private theorem n4010_0_0j9 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4010_0_0v (by simp) n4010_0_0t9
private theorem n4010_0_0j4 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4010_valid endpointValue4011_valid endpointPass4010_4
private theorem n4010_0_0j10 : SpanFeatureComponent (atomOwner ⟨4010,by decide⟩) 126 (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) (⟨132871477,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4010_valid endpointValue4011_valid endpointPass4010_10
theorem atomReplay4010 : Numerics.SpanFeatureBounds (atomOwner ⟨4010,by decide⟩) (atomSpan ⟨4010,by decide⟩) (atomLeft ⟨4010,by decide⟩) (atomRight ⟨4010,by decide⟩) := by
  have hs : atomSpan ⟨4010,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4010,by decide⟩ = (⟨28699835311,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4010,by decide⟩ = (⟨132871477,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4010_0_0j0
  · exact n4010_0_0j1
  · exact n4010_0_0j2
  · exact n4010_0_0j3
  · exact n4010_0_0j4
  · exact n4010_0_0j5
  · exact n4010_0_0j6
  · exact n4010_0_0j7
  · exact n4010_0_0j8
  · exact n4010_0_0j9
  · exact n4010_0_0j10
private theorem n4011_0_0j0 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t0
private theorem n4011_0_0j1 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t1
private theorem n4011_0_0j2 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t2
private theorem n4011_0_0j3 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t3
private theorem n4011_0_0j5 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t5
private theorem n4011_0_0j6 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4011_0_0v (fun _ => activeSpan126) n4011_0_0t6
private theorem n4011_0_0j7 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t7
private theorem n4011_0_0j8 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t8
private theorem n4011_0_0j9 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4011_0_0v (by simp) n4011_0_0t9
private theorem n4011_0_0j4 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4011_valid endpointValue4012_valid endpointPass4011_4
private theorem n4011_0_0j10 : SpanFeatureComponent (atomOwner ⟨4011,by decide⟩) 126 (⟨132871477,209715200,by decide,by decide⟩ : ℚ) (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4011_valid endpointValue4012_valid endpointPass4011_10
theorem atomReplay4011 : Numerics.SpanFeatureBounds (atomOwner ⟨4011,by decide⟩) (atomSpan ⟨4011,by decide⟩) (atomLeft ⟨4011,by decide⟩) (atomRight ⟨4011,by decide⟩) := by
  have hs : atomSpan ⟨4011,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4011,by decide⟩ = (⟨132871477,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4011,by decide⟩ = (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4011_0_0j0
  · exact n4011_0_0j1
  · exact n4011_0_0j2
  · exact n4011_0_0j3
  · exact n4011_0_0j4
  · exact n4011_0_0j5
  · exact n4011_0_0j6
  · exact n4011_0_0j7
  · exact n4011_0_0j8
  · exact n4011_0_0j9
  · exact n4011_0_0j10
private theorem n4012_0_0j0 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t0
private theorem n4012_0_0j1 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t1
private theorem n4012_0_0j2 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t2
private theorem n4012_0_0j3 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t3
private theorem n4012_0_0j5 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t5
private theorem n4012_0_0j6 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4012_0_0v (fun _ => activeSpan126) n4012_0_0t6
private theorem n4012_0_0j7 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t7
private theorem n4012_0_0j8 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t8
private theorem n4012_0_0j9 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4012_0_0v (by simp) n4012_0_0t9
private theorem n4012_0_0j4 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4012_valid endpointValue4013_valid endpointPass4012_4
private theorem n4012_0_0j10 : SpanFeatureComponent (atomOwner ⟨4012,by decide⟩) 126 (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) (⟨448453819,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4012_valid endpointValue4013_valid endpointPass4012_10
theorem atomReplay4012 : Numerics.SpanFeatureBounds (atomOwner ⟨4012,by decide⟩) (atomSpan ⟨4012,by decide⟩) (atomLeft ⟨4012,by decide⟩) (atomRight ⟨4012,by decide⟩) := by
  have hs : atomSpan ⟨4012,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4012,by decide⟩ = (⟨28700642069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4012,by decide⟩ = (⟨448453819,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4012_0_0j0
  · exact n4012_0_0j1
  · exact n4012_0_0j2
  · exact n4012_0_0j3
  · exact n4012_0_0j4
  · exact n4012_0_0j5
  · exact n4012_0_0j6
  · exact n4012_0_0j7
  · exact n4012_0_0j8
  · exact n4012_0_0j9
  · exact n4012_0_0j10
private theorem n4013_0_0j0 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t0
private theorem n4013_0_0j1 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t1
private theorem n4013_0_0j2 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t2
private theorem n4013_0_0j3 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t3
private theorem n4013_0_0j5 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t5
private theorem n4013_0_0j6 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4013_0_0v (fun _ => activeSpan126) n4013_0_0t6
private theorem n4013_0_0j7 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t7
private theorem n4013_0_0j8 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t8
private theorem n4013_0_0j9 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4013_0_0v (by simp) n4013_0_0t9
private theorem n4013_0_0j4 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4013_valid endpointValue4014_valid endpointPass4013_4
private theorem n4013_0_0j10 : SpanFeatureComponent (atomOwner ⟨4013,by decide⟩) 126 (⟨448453819,707788800,by decide,by decide⟩ : ℚ) (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4013_valid endpointValue4014_valid endpointPass4013_10
theorem atomReplay4013 : Numerics.SpanFeatureBounds (atomOwner ⟨4013,by decide⟩) (atomSpan ⟨4013,by decide⟩) (atomLeft ⟨4013,by decide⟩) (atomRight ⟨4013,by decide⟩) := by
  have hs : atomSpan ⟨4013,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4013,by decide⟩ = (⟨448453819,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4013,by decide⟩ = (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4013_0_0j0
  · exact n4013_0_0j1
  · exact n4013_0_0j2
  · exact n4013_0_0j3
  · exact n4013_0_0j4
  · exact n4013_0_0j5
  · exact n4013_0_0j6
  · exact n4013_0_0j7
  · exact n4013_0_0j8
  · exact n4013_0_0j9
  · exact n4013_0_0j10
private theorem n4014_0_0j0 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t0
private theorem n4014_0_0j1 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t1
private theorem n4014_0_0j2 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t2
private theorem n4014_0_0j3 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t3
private theorem n4014_0_0j5 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t5
private theorem n4014_0_0j6 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4014_0_0v (fun _ => activeSpan126) n4014_0_0t6
private theorem n4014_0_0j7 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t7
private theorem n4014_0_0j8 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t8
private theorem n4014_0_0j9 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4014_0_0v (by simp) n4014_0_0t9
private theorem n4014_0_0j4 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4014_valid endpointValue4015_valid endpointPass4014_4
private theorem n4014_0_0j10 : SpanFeatureComponent (atomOwner ⟨4014,by decide⟩) 126 (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4014_valid endpointValue4015_valid endpointPass4014_10
theorem atomReplay4014 : Numerics.SpanFeatureBounds (atomOwner ⟨4014,by decide⟩) (atomSpan ⟨4014,by decide⟩) (atomLeft ⟨4014,by decide⟩) (atomRight ⟨4014,by decide⟩) := by
  have hs : atomSpan ⟨4014,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4014,by decide⟩ = (⟨1063016521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4014,by decide⟩ = (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4014_0_0j0
  · exact n4014_0_0j1
  · exact n4014_0_0j2
  · exact n4014_0_0j3
  · exact n4014_0_0j4
  · exact n4014_0_0j5
  · exact n4014_0_0j6
  · exact n4014_0_0j7
  · exact n4014_0_0j8
  · exact n4014_0_0j9
  · exact n4014_0_0j10
private theorem n4015_0_0j0 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t0
private theorem n4015_0_0j1 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t1
private theorem n4015_0_0j2 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t2
private theorem n4015_0_0j3 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t3
private theorem n4015_0_0j5 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t5
private theorem n4015_0_0j6 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4015_0_0v (fun _ => activeSpan126) n4015_0_0t6
private theorem n4015_0_0j7 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t7
private theorem n4015_0_0j8 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t8
private theorem n4015_0_0j9 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4015_0_0v (by simp) n4015_0_0t9
private theorem n4015_0_0j4 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4015_valid endpointValue4016_valid endpointPass4015_4
private theorem n4015_0_0j10 : SpanFeatureComponent (atomOwner ⟨4015,by decide⟩) 126 (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4015_valid endpointValue4016_valid endpointPass4015_10
theorem atomReplay4015 : Numerics.SpanFeatureBounds (atomOwner ⟨4015,by decide⟩) (atomSpan ⟨4015,by decide⟩) (atomLeft ⟨4015,by decide⟩) (atomRight ⟨4015,by decide⟩) := by
  have hs : atomSpan ⟨4015,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4015,by decide⟩ = (⟨3587730877,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4015,by decide⟩ = (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4015_0_0j0
  · exact n4015_0_0j1
  · exact n4015_0_0j2
  · exact n4015_0_0j3
  · exact n4015_0_0j4
  · exact n4015_0_0j5
  · exact n4015_0_0j6
  · exact n4015_0_0j7
  · exact n4015_0_0j8
  · exact n4015_0_0j9
  · exact n4015_0_0j10
private theorem n4016_0_0j0 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t0
private theorem n4016_0_0j1 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t1
private theorem n4016_0_0j2 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t2
private theorem n4016_0_0j3 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t3
private theorem n4016_0_0j5 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t5
private theorem n4016_0_0j6 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4016_0_0v (fun _ => activeSpan126) n4016_0_0t6
private theorem n4016_0_0j7 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t7
private theorem n4016_0_0j8 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t8
private theorem n4016_0_0j9 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4016_0_0v (by simp) n4016_0_0t9
private theorem n4016_0_0j4 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4016_valid endpointValue4017_valid endpointPass4016_4
private theorem n4016_0_0j10 : SpanFeatureComponent (atomOwner ⟨4016,by decide⟩) 126 (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) (⟨2076291,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4016_valid endpointValue4017_valid endpointPass4016_10
theorem atomReplay4016 : Numerics.SpanFeatureBounds (atomOwner ⟨4016,by decide⟩) (atomSpan ⟨4016,by decide⟩) (atomLeft ⟨4016,by decide⟩) (atomRight ⟨4016,by decide⟩) := by
  have hs : atomSpan ⟨4016,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4016,by decide⟩ = (⟨28702247257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4016,by decide⟩ = (⟨2076291,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4016_0_0j0
  · exact n4016_0_0j1
  · exact n4016_0_0j2
  · exact n4016_0_0j3
  · exact n4016_0_0j4
  · exact n4016_0_0j5
  · exact n4016_0_0j6
  · exact n4016_0_0j7
  · exact n4016_0_0j8
  · exact n4016_0_0j9
  · exact n4016_0_0j10
private theorem n4017_0_0j0 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t0
private theorem n4017_0_0j1 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t1
private theorem n4017_0_0j2 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t2
private theorem n4017_0_0j3 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t3
private theorem n4017_0_0j5 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t5
private theorem n4017_0_0j6 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4017_0_0v (fun _ => activeSpan126) n4017_0_0t6
private theorem n4017_0_0j7 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t7
private theorem n4017_0_0j8 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t8
private theorem n4017_0_0j9 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4017_0_0v (by simp) n4017_0_0t9
private theorem n4017_0_0j4 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4017_valid endpointValue4018_valid endpointPass4017_4
private theorem n4017_0_0j10 : SpanFeatureComponent (atomOwner ⟨4017,by decide⟩) 126 (⟨2076291,3276800,by decide,by decide⟩ : ℚ) (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4017_valid endpointValue4018_valid endpointPass4017_10
theorem atomReplay4017 : Numerics.SpanFeatureBounds (atomOwner ⟨4017,by decide⟩) (atomSpan ⟨4017,by decide⟩) (atomLeft ⟨4017,by decide⟩) (atomRight ⟨4017,by decide⟩) := by
  have hs : atomSpan ⟨4017,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4017,by decide⟩ = (⟨2076291,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4017,by decide⟩ = (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4017_0_0j0
  · exact n4017_0_0j1
  · exact n4017_0_0j2
  · exact n4017_0_0j3
  · exact n4017_0_0j4
  · exact n4017_0_0j5
  · exact n4017_0_0j6
  · exact n4017_0_0j7
  · exact n4017_0_0j8
  · exact n4017_0_0j9
  · exact n4017_0_0j10
private theorem n4018_0_0j0 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t0
private theorem n4018_0_0j1 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t1
private theorem n4018_0_0j2 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t2
private theorem n4018_0_0j3 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t3
private theorem n4018_0_0j5 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t5
private theorem n4018_0_0j6 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4018_0_0v (fun _ => activeSpan126) n4018_0_0t6
private theorem n4018_0_0j7 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t7
private theorem n4018_0_0j8 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t8
private theorem n4018_0_0j9 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4018_0_0v (by simp) n4018_0_0t9
private theorem n4018_0_0j4 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4018_valid endpointValue4019_valid endpointPass4018_4
private theorem n4018_0_0j10 : SpanFeatureComponent (atomOwner ⟨4018,by decide⟩) 126 (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4018_valid endpointValue4019_valid endpointPass4018_10
theorem atomReplay4018 : Numerics.SpanFeatureBounds (atomOwner ⟨4018,by decide⟩) (atomSpan ⟨4018,by decide⟩) (atomLeft ⟨4018,by decide⟩) (atomRight ⟨4018,by decide⟩) := by
  have hs : atomSpan ⟨4018,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4018,by decide⟩ = (⟨28703045591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4018,by decide⟩ = (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4018_0_0j0
  · exact n4018_0_0j1
  · exact n4018_0_0j2
  · exact n4018_0_0j3
  · exact n4018_0_0j4
  · exact n4018_0_0j5
  · exact n4018_0_0j6
  · exact n4018_0_0j7
  · exact n4018_0_0j8
  · exact n4018_0_0j9
  · exact n4018_0_0j10
private theorem n4019_0_0j0 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t0
private theorem n4019_0_0j1 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t1
private theorem n4019_0_0j2 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t2
private theorem n4019_0_0j3 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t3
private theorem n4019_0_0j5 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t5
private theorem n4019_0_0j6 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4019_0_0v (fun _ => activeSpan126) n4019_0_0t6
private theorem n4019_0_0j7 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t7
private theorem n4019_0_0j8 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t8
private theorem n4019_0_0j9 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4019_0_0v (by simp) n4019_0_0t9
private theorem n4019_0_0j4 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4019_valid endpointValue4020_valid endpointPass4019_4
private theorem n4019_0_0j10 : SpanFeatureComponent (atomOwner ⟨4019,by decide⟩) 126 (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4019_valid endpointValue4020_valid endpointPass4019_10
theorem atomReplay4019 : Numerics.SpanFeatureBounds (atomOwner ⟨4019,by decide⟩) (atomSpan ⟨4019,by decide⟩) (atomLeft ⟨4019,by decide⟩) (atomRight ⟨4019,by decide⟩) := by
  have hs : atomSpan ⟨4019,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4019,by decide⟩ = (⟨3587930459,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4019,by decide⟩ = (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4019_0_0j0
  · exact n4019_0_0j1
  · exact n4019_0_0j2
  · exact n4019_0_0j3
  · exact n4019_0_0j4
  · exact n4019_0_0j5
  · exact n4019_0_0j6
  · exact n4019_0_0j7
  · exact n4019_0_0j8
  · exact n4019_0_0j9
  · exact n4019_0_0j10
private theorem n4020_0_0j0 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t0
private theorem n4020_0_0j1 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t1
private theorem n4020_0_0j2 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t2
private theorem n4020_0_0j3 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t3
private theorem n4020_0_0j5 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t5
private theorem n4020_0_0j6 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4020_0_0v (fun _ => activeSpan126) n4020_0_0t6
private theorem n4020_0_0j7 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t7
private theorem n4020_0_0j8 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t8
private theorem n4020_0_0j9 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4020_0_0v (by simp) n4020_0_0t9
private theorem n4020_0_0j4 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4020_valid endpointValue4021_valid endpointPass4020_4
private theorem n4020_0_0j10 : SpanFeatureComponent (atomOwner ⟨4020,by decide⟩) 126 (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) (⟨448503713,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4020_valid endpointValue4021_valid endpointPass4020_10
theorem atomReplay4020 : Numerics.SpanFeatureBounds (atomOwner ⟨4020,by decide⟩) (atomSpan ⟨4020,by decide⟩) (atomLeft ⟨4020,by decide⟩) (atomRight ⟨4020,by decide⟩) := by
  have hs : atomSpan ⟨4020,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4020,by decide⟩ = (⟨1063105223,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4020,by decide⟩ = (⟨448503713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4020_0_0j0
  · exact n4020_0_0j1
  · exact n4020_0_0j2
  · exact n4020_0_0j3
  · exact n4020_0_0j4
  · exact n4020_0_0j5
  · exact n4020_0_0j6
  · exact n4020_0_0j7
  · exact n4020_0_0j8
  · exact n4020_0_0j9
  · exact n4020_0_0j10
private theorem n4021_0_0j0 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t0
private theorem n4021_0_0j1 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t1
private theorem n4021_0_0j2 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t2
private theorem n4021_0_0j3 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t3
private theorem n4021_0_0j5 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t5
private theorem n4021_0_0j6 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4021_0_0v (fun _ => activeSpan126) n4021_0_0t6
private theorem n4021_0_0j7 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t7
private theorem n4021_0_0j8 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t8
private theorem n4021_0_0j9 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4021_0_0v (by simp) n4021_0_0t9
private theorem n4021_0_0j4 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4021_valid endpointValue4022_valid endpointPass4021_4
private theorem n4021_0_0j10 : SpanFeatureComponent (atomOwner ⟨4021,by decide⟩) 126 (⟨448503713,707788800,by decide,by decide⟩ : ℚ) (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4021_valid endpointValue4022_valid endpointPass4021_10
theorem atomReplay4021 : Numerics.SpanFeatureBounds (atomOwner ⟨4021,by decide⟩) (atomSpan ⟨4021,by decide⟩) (atomLeft ⟨4021,by decide⟩) (atomRight ⟨4021,by decide⟩) := by
  have hs : atomSpan ⟨4021,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4021,by decide⟩ = (⟨448503713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4021,by decide⟩ = (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4021_0_0j0
  · exact n4021_0_0j1
  · exact n4021_0_0j2
  · exact n4021_0_0j3
  · exact n4021_0_0j4
  · exact n4021_0_0j5
  · exact n4021_0_0j6
  · exact n4021_0_0j7
  · exact n4021_0_0j8
  · exact n4021_0_0j9
  · exact n4021_0_0j10
private theorem n4022_0_0j0 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t0
private theorem n4022_0_0j1 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t1
private theorem n4022_0_0j2 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t2
private theorem n4022_0_0j3 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t3
private theorem n4022_0_0j5 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t5
private theorem n4022_0_0j6 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4022_0_0v (fun _ => activeSpan126) n4022_0_0t6
private theorem n4022_0_0j7 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t7
private theorem n4022_0_0j8 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t8
private theorem n4022_0_0j9 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4022_0_0v (by simp) n4022_0_0t9
private theorem n4022_0_0j4 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4022_valid endpointValue4023_valid endpointPass4022_4
private theorem n4022_0_0j10 : SpanFeatureComponent (atomOwner ⟨4022,by decide⟩) 126 (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) (⟨132893651,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4022_valid endpointValue4023_valid endpointPass4022_10
theorem atomReplay4022 : Numerics.SpanFeatureBounds (atomOwner ⟨4022,by decide⟩) (atomSpan ⟨4022,by decide⟩) (atomLeft ⟨4022,by decide⟩) (atomRight ⟨4022,by decide⟩) := by
  have hs : atomSpan ⟨4022,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4022,by decide⟩ = (⟨28704633499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4022,by decide⟩ = (⟨132893651,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4022_0_0j0
  · exact n4022_0_0j1
  · exact n4022_0_0j2
  · exact n4022_0_0j3
  · exact n4022_0_0j4
  · exact n4022_0_0j5
  · exact n4022_0_0j6
  · exact n4022_0_0j7
  · exact n4022_0_0j8
  · exact n4022_0_0j9
  · exact n4022_0_0j10
private theorem n4023_0_0j0 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t0
private theorem n4023_0_0j1 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t1
private theorem n4023_0_0j2 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t2
private theorem n4023_0_0j3 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t3
private theorem n4023_0_0j5 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t5
private theorem n4023_0_0j6 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4023_0_0v (fun _ => activeSpan126) n4023_0_0t6
private theorem n4023_0_0j7 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t7
private theorem n4023_0_0j8 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t8
private theorem n4023_0_0j9 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4023_0_0v (by simp) n4023_0_0t9
private theorem n4023_0_0j4 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4023_valid endpointValue4024_valid endpointPass4023_4
private theorem n4023_0_0j10 : SpanFeatureComponent (atomOwner ⟨4023,by decide⟩) 126 (⟨132893651,209715200,by decide,by decide⟩ : ℚ) (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4023_valid endpointValue4024_valid endpointPass4023_10
theorem atomReplay4023 : Numerics.SpanFeatureBounds (atomOwner ⟨4023,by decide⟩) (atomSpan ⟨4023,by decide⟩) (atomLeft ⟨4023,by decide⟩) (atomRight ⟨4023,by decide⟩) := by
  have hs : atomSpan ⟨4023,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4023,by decide⟩ = (⟨132893651,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4023,by decide⟩ = (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4023_0_0j0
  · exact n4023_0_0j1
  · exact n4023_0_0j2
  · exact n4023_0_0j3
  · exact n4023_0_0j4
  · exact n4023_0_0j5
  · exact n4023_0_0j6
  · exact n4023_0_0j7
  · exact n4023_0_0j8
  · exact n4023_0_0j9
  · exact n4023_0_0j10
private theorem n4024_0_0j0 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t0
private theorem n4024_0_0j1 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t1
private theorem n4024_0_0j2 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t2
private theorem n4024_0_0j3 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t3
private theorem n4024_0_0j5 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t5
private theorem n4024_0_0j6 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4024_0_0v (fun _ => activeSpan126) n4024_0_0t6
private theorem n4024_0_0j7 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t7
private theorem n4024_0_0j8 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t8
private theorem n4024_0_0j9 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4024_0_0v (by simp) n4024_0_0t9
private theorem n4024_0_0j4 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4024_valid endpointValue4025_valid endpointPass4024_4
private theorem n4024_0_0j10 : SpanFeatureComponent (atomOwner ⟨4024,by decide⟩) 126 (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) (⟨1711,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4024_valid endpointValue4025_valid endpointPass4024_10
theorem atomReplay4024 : Numerics.SpanFeatureBounds (atomOwner ⟨4024,by decide⟩) (atomSpan ⟨4024,by decide⟩) (atomLeft ⟨4024,by decide⟩) (atomRight ⟨4024,by decide⟩) := by
  have hs : atomSpan ⟨4024,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4024,by decide⟩ = (⟨28705422977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4024,by decide⟩ = (⟨1711,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4024_0_0j0
  · exact n4024_0_0j1
  · exact n4024_0_0j2
  · exact n4024_0_0j3
  · exact n4024_0_0j4
  · exact n4024_0_0j5
  · exact n4024_0_0j6
  · exact n4024_0_0j7
  · exact n4024_0_0j8
  · exact n4024_0_0j9
  · exact n4024_0_0j10
private theorem n4025_0_0j0 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t0
private theorem n4025_0_0j1 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t1
private theorem n4025_0_0j2 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t2
private theorem n4025_0_0j3 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t3
private theorem n4025_0_0j5 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t5
private theorem n4025_0_0j6 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4025_0_0v (fun _ => activeSpan126) n4025_0_0t6
private theorem n4025_0_0j7 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t7
private theorem n4025_0_0j8 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t8
private theorem n4025_0_0j9 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4025_0_0v (by simp) n4025_0_0t9
private theorem n4025_0_0j4 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4025_valid endpointValue4026_valid endpointPass4025_4
private theorem n4025_0_0j10 : SpanFeatureComponent (atomOwner ⟨4025,by decide⟩) 126 (⟨1711,2700,by decide,by decide⟩ : ℚ) (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4025_valid endpointValue4026_valid endpointPass4025_10
theorem atomReplay4025 : Numerics.SpanFeatureBounds (atomOwner ⟨4025,by decide⟩) (atomSpan ⟨4025,by decide⟩) (atomLeft ⟨4025,by decide⟩) (atomRight ⟨4025,by decide⟩) := by
  have hs : atomSpan ⟨4025,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4025,by decide⟩ = (⟨1711,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4025,by decide⟩ = (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4025_0_0j0
  · exact n4025_0_0j1
  · exact n4025_0_0j2
  · exact n4025_0_0j3
  · exact n4025_0_0j4
  · exact n4025_0_0j5
  · exact n4025_0_0j6
  · exact n4025_0_0j7
  · exact n4025_0_0j8
  · exact n4025_0_0j9
  · exact n4025_0_0j10
private theorem n4026_0_0j0 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t0
private theorem n4026_0_0j1 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t1
private theorem n4026_0_0j2 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t2
private theorem n4026_0_0j3 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t3
private theorem n4026_0_0j5 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t5
private theorem n4026_0_0j6 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4026_0_0v (fun _ => activeSpan126) n4026_0_0t6
private theorem n4026_0_0j7 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t7
private theorem n4026_0_0j8 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t8
private theorem n4026_0_0j9 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4026_0_0v (by simp) n4026_0_0t9
private theorem n4026_0_0j4 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4026_valid endpointValue4027_valid endpointPass4026_4
private theorem n4026_0_0j10 : SpanFeatureComponent (atomOwner ⟨4026,by decide⟩) 126 (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4026_valid endpointValue4027_valid endpointPass4026_10
theorem atomReplay4026 : Numerics.SpanFeatureBounds (atomOwner ⟨4026,by decide⟩) (atomSpan ⟨4026,by decide⟩) (atomLeft ⟨4026,by decide⟩) (atomRight ⟨4026,by decide⟩) := by
  have hs : atomSpan ⟨4026,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4026,by decide⟩ = (⟨1063192941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4026,by decide⟩ = (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4026_0_0j0
  · exact n4026_0_0j1
  · exact n4026_0_0j2
  · exact n4026_0_0j3
  · exact n4026_0_0j4
  · exact n4026_0_0j5
  · exact n4026_0_0j6
  · exact n4026_0_0j7
  · exact n4026_0_0j8
  · exact n4026_0_0j9
  · exact n4026_0_0j10
private theorem n4027_0_0j0 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t0
private theorem n4027_0_0j1 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t1
private theorem n4027_0_0j2 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t2
private theorem n4027_0_0j3 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t3
private theorem n4027_0_0j5 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t5
private theorem n4027_0_0j6 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4027_0_0v (fun _ => activeSpan126) n4027_0_0t6
private theorem n4027_0_0j7 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t7
private theorem n4027_0_0j8 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t8
private theorem n4027_0_0j9 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4027_0_0v (by simp) n4027_0_0t9
private theorem n4027_0_0j4 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4027_valid endpointValue4028_valid endpointPass4027_4
private theorem n4027_0_0j10 : SpanFeatureComponent (atomOwner ⟨4027,by decide⟩) 126 (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4027_valid endpointValue4028_valid endpointPass4027_10
theorem atomReplay4027 : Numerics.SpanFeatureBounds (atomOwner ⟨4027,by decide⟩) (atomSpan ⟨4027,by decide⟩) (atomLeft ⟨4027,by decide⟩) (atomRight ⟨4027,by decide⟩) := by
  have hs : atomSpan ⟨4027,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4027,by decide⟩ = (⟨3588325183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4027,by decide⟩ = (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4027_0_0j0
  · exact n4027_0_0j1
  · exact n4027_0_0j2
  · exact n4027_0_0j3
  · exact n4027_0_0j4
  · exact n4027_0_0j5
  · exact n4027_0_0j6
  · exact n4027_0_0j7
  · exact n4027_0_0j8
  · exact n4027_0_0j9
  · exact n4027_0_0j10
private theorem n4028_0_0j0 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t0
private theorem n4028_0_0j1 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t1
private theorem n4028_0_0j2 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t2
private theorem n4028_0_0j3 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t3
private theorem n4028_0_0j5 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t5
private theorem n4028_0_0j6 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4028_0_0v (fun _ => activeSpan126) n4028_0_0t6
private theorem n4028_0_0j7 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t7
private theorem n4028_0_0j8 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t8
private theorem n4028_0_0j9 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4028_0_0v (by simp) n4028_0_0t9
private theorem n4028_0_0j4 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4028_valid endpointValue4029_valid endpointPass4028_4
private theorem n4028_0_0j10 : SpanFeatureComponent (atomOwner ⟨4028,by decide⟩) 126 (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) (⟨16613069,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4028_valid endpointValue4029_valid endpointPass4028_10
theorem atomReplay4028 : Numerics.SpanFeatureBounds (atomOwner ⟨4028,by decide⟩) (atomSpan ⟨4028,by decide⟩) (atomLeft ⟨4028,by decide⟩) (atomRight ⟨4028,by decide⟩) := by
  have hs : atomSpan ⟨4028,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4028,by decide⟩ = (⟨28706992741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4028,by decide⟩ = (⟨16613069,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4028_0_0j0
  · exact n4028_0_0j1
  · exact n4028_0_0j2
  · exact n4028_0_0j3
  · exact n4028_0_0j4
  · exact n4028_0_0j5
  · exact n4028_0_0j6
  · exact n4028_0_0j7
  · exact n4028_0_0j8
  · exact n4028_0_0j9
  · exact n4028_0_0j10
private theorem n4029_0_0j0 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t0
private theorem n4029_0_0j1 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t1
private theorem n4029_0_0j2 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t2
private theorem n4029_0_0j3 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t3
private theorem n4029_0_0j5 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t5
private theorem n4029_0_0j6 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4029_0_0v (fun _ => activeSpan126) n4029_0_0t6
private theorem n4029_0_0j7 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t7
private theorem n4029_0_0j8 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t8
private theorem n4029_0_0j9 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4029_0_0v (by simp) n4029_0_0t9
private theorem n4029_0_0j4 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4029_valid endpointValue4030_valid endpointPass4029_4
private theorem n4029_0_0j10 : SpanFeatureComponent (atomOwner ⟨4029,by decide⟩) 126 (⟨16613069,26214400,by decide,by decide⟩ : ℚ) (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4029_valid endpointValue4030_valid endpointPass4029_10
theorem atomReplay4029 : Numerics.SpanFeatureBounds (atomOwner ⟨4029,by decide⟩) (atomSpan ⟨4029,by decide⟩) (atomLeft ⟨4029,by decide⟩) (atomRight ⟨4029,by decide⟩) := by
  have hs : atomSpan ⟨4029,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4029,by decide⟩ = (⟨16613069,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4029,by decide⟩ = (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4029_0_0j0
  · exact n4029_0_0j1
  · exact n4029_0_0j2
  · exact n4029_0_0j3
  · exact n4029_0_0j4
  · exact n4029_0_0j5
  · exact n4029_0_0j6
  · exact n4029_0_0j7
  · exact n4029_0_0j8
  · exact n4029_0_0j9
  · exact n4029_0_0j10
private theorem n4030_0_0j0 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t0
private theorem n4030_0_0j1 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t1
private theorem n4030_0_0j2 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t2
private theorem n4030_0_0j3 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t3
private theorem n4030_0_0j5 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t5
private theorem n4030_0_0j6 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4030_0_0v (fun _ => activeSpan126) n4030_0_0t6
private theorem n4030_0_0j7 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t7
private theorem n4030_0_0j8 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t8
private theorem n4030_0_0j9 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4030_0_0v (by simp) n4030_0_0t9
private theorem n4030_0_0j4 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4030_valid endpointValue4031_valid endpointPass4030_4
private theorem n4030_0_0j10 : SpanFeatureComponent (atomOwner ⟨4030,by decide⟩) 126 (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4030_valid endpointValue4031_valid endpointPass4030_10
theorem atomReplay4030 : Numerics.SpanFeatureBounds (atomOwner ⟨4030,by decide⟩) (atomSpan ⟨4030,by decide⟩) (atomLeft ⟨4030,by decide⟩) (atomRight ⟨4030,by decide⟩) := by
  have hs : atomSpan ⟨4030,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4030,by decide⟩ = (⟨28707772931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4030,by decide⟩ = (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4030_0_0j0
  · exact n4030_0_0j1
  · exact n4030_0_0j2
  · exact n4030_0_0j3
  · exact n4030_0_0j4
  · exact n4030_0_0j5
  · exact n4030_0_0j6
  · exact n4030_0_0j7
  · exact n4030_0_0j8
  · exact n4030_0_0j9
  · exact n4030_0_0j10
private theorem n4031_0_0j0 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t0
private theorem n4031_0_0j1 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t1
private theorem n4031_0_0j2 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t2
private theorem n4031_0_0j3 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t3
private theorem n4031_0_0j5 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t5
private theorem n4031_0_0j6 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4031_0_0v (fun _ => activeSpan126) n4031_0_0t6
private theorem n4031_0_0j7 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t7
private theorem n4031_0_0j8 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t8
private theorem n4031_0_0j9 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4031_0_0v (by simp) n4031_0_0t9
private theorem n4031_0_0j4 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4031_valid endpointValue4032_valid endpointPass4031_4
private theorem n4031_0_0j10 : SpanFeatureComponent (atomOwner ⟨4031,by decide⟩) 126 (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4031_valid endpointValue4032_valid endpointPass4031_10
theorem atomReplay4031 : Numerics.SpanFeatureBounds (atomOwner ⟨4031,by decide⟩) (atomSpan ⟨4031,by decide⟩) (atomLeft ⟨4031,by decide⟩) (atomRight ⟨4031,by decide⟩) := by
  have hs : atomSpan ⟨4031,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4031,by decide⟩ = (⟨3588520229,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4031,by decide⟩ = (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4031_0_0j0
  · exact n4031_0_0j1
  · exact n4031_0_0j2
  · exact n4031_0_0j3
  · exact n4031_0_0j4
  · exact n4031_0_0j5
  · exact n4031_0_0j6
  · exact n4031_0_0j7
  · exact n4031_0_0j8
  · exact n4031_0_0j9
  · exact n4031_0_0j10

theorem replayPart125 : CoversIndices AtomReplayed 4000 4032 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4000 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4000
  · intro h
    exact atomReplay4001
  · intro h
    exact atomReplay4002
  · intro h
    exact atomReplay4003
  · intro h
    exact atomReplay4004
  · intro h
    exact atomReplay4005
  · intro h
    exact atomReplay4006
  · intro h
    exact atomReplay4007
  · intro h
    exact atomReplay4008
  · intro h
    exact atomReplay4009
  · intro h
    exact atomReplay4010
  · intro h
    exact atomReplay4011
  · intro h
    exact atomReplay4012
  · intro h
    exact atomReplay4013
  · intro h
    exact atomReplay4014
  · intro h
    exact atomReplay4015
  · intro h
    exact atomReplay4016
  · intro h
    exact atomReplay4017
  · intro h
    exact atomReplay4018
  · intro h
    exact atomReplay4019
  · intro h
    exact atomReplay4020
  · intro h
    exact atomReplay4021
  · intro h
    exact atomReplay4022
  · intro h
    exact atomReplay4023
  · intro h
    exact atomReplay4024
  · intro h
    exact atomReplay4025
  · intro h
    exact atomReplay4026
  · intro h
    exact atomReplay4027
  · intro h
    exact atomReplay4028
  · intro h
    exact atomReplay4029
  · intro h
    exact atomReplay4030
  · intro h
    exact atomReplay4031
end Frankl.CertificateFeature
