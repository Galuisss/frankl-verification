import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part109
import Frankl.CertificateFeatureReplay.Part107
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3488_0_0j0 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t0
private theorem n3488_0_0j1 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t1
private theorem n3488_0_0j2 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t2
private theorem n3488_0_0j3 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t3
private theorem n3488_0_0j5 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t5
private theorem n3488_0_0j6 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3488_0_0v (fun _ => activeSpan125) n3488_0_0t6
private theorem n3488_0_0j7 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t7
private theorem n3488_0_0j8 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t8
private theorem n3488_0_0j9 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3488_0_0v (by simp) n3488_0_0t9
private theorem n3488_0_0j4 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3488_valid endpointValue3489_valid endpointPass3488_4
private theorem n3488_0_0j10 : SpanFeatureComponent (atomOwner ⟨3488,by decide⟩) 125 (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3488_valid endpointValue3489_valid endpointPass3488_10
theorem atomReplay3488 : Numerics.SpanFeatureBounds (atomOwner ⟨3488,by decide⟩) (atomSpan ⟨3488,by decide⟩) (atomLeft ⟨3488,by decide⟩) (atomRight ⟨3488,by decide⟩) := by
  have hs : atomSpan ⟨3488,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3488,by decide⟩ = (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3488,by decide⟩ = (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3488_0_0j0
  · exact n3488_0_0j1
  · exact n3488_0_0j2
  · exact n3488_0_0j3
  · exact n3488_0_0j4
  · exact n3488_0_0j5
  · exact n3488_0_0j6
  · exact n3488_0_0j7
  · exact n3488_0_0j8
  · exact n3488_0_0j9
  · exact n3488_0_0j10
private theorem n3489_0_0j0 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t0
private theorem n3489_0_0j1 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t1
private theorem n3489_0_0j2 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t2
private theorem n3489_0_0j3 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t3
private theorem n3489_0_0j5 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t5
private theorem n3489_0_0j6 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3489_0_0v (fun _ => activeSpan125) n3489_0_0t6
private theorem n3489_0_0j7 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t7
private theorem n3489_0_0j8 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t8
private theorem n3489_0_0j9 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3489_0_0v (by simp) n3489_0_0t9
private theorem n3489_0_0j4 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3489_valid endpointValue3490_valid endpointPass3489_4
private theorem n3489_0_0j10 : SpanFeatureComponent (atomOwner ⟨3489,by decide⟩) 125 (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3489_valid endpointValue3490_valid endpointPass3489_10
theorem atomReplay3489 : Numerics.SpanFeatureBounds (atomOwner ⟨3489,by decide⟩) (atomSpan ⟨3489,by decide⟩) (atomLeft ⟨3489,by decide⟩) (atomRight ⟨3489,by decide⟩) := by
  have hs : atomSpan ⟨3489,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3489,by decide⟩ = (⟨712268701,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3489,by decide⟩ = (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3489_0_0j0
  · exact n3489_0_0j1
  · exact n3489_0_0j2
  · exact n3489_0_0j3
  · exact n3489_0_0j4
  · exact n3489_0_0j5
  · exact n3489_0_0j6
  · exact n3489_0_0j7
  · exact n3489_0_0j8
  · exact n3489_0_0j9
  · exact n3489_0_0j10
private theorem n3490_0_0j0 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t0
private theorem n3490_0_0j1 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t1
private theorem n3490_0_0j2 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t2
private theorem n3490_0_0j3 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t3
private theorem n3490_0_0j5 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t5
private theorem n3490_0_0j6 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3490_0_0v (fun _ => activeSpan125) n3490_0_0t6
private theorem n3490_0_0j7 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t7
private theorem n3490_0_0j8 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t8
private theorem n3490_0_0j9 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3490_0_0v (by simp) n3490_0_0t9
private theorem n3490_0_0j4 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3490_valid endpointValue3491_valid endpointPass3490_4
private theorem n3490_0_0j10 : SpanFeatureComponent (atomOwner ⟨3490,by decide⟩) 125 (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) (⟨869491,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3490_valid endpointValue3491_valid endpointPass3490_10
theorem atomReplay3490 : Numerics.SpanFeatureBounds (atomOwner ⟨3490,by decide⟩) (atomSpan ⟨3490,by decide⟩) (atomLeft ⟨3490,by decide⟩) (atomRight ⟨3490,by decide⟩) := by
  have hs : atomSpan ⟨3490,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3490,by decide⟩ = (⟨1055226483,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3490,by decide⟩ = (⟨869491,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3490_0_0j0
  · exact n3490_0_0j1
  · exact n3490_0_0j2
  · exact n3490_0_0j3
  · exact n3490_0_0j4
  · exact n3490_0_0j5
  · exact n3490_0_0j6
  · exact n3490_0_0j7
  · exact n3490_0_0j8
  · exact n3490_0_0j9
  · exact n3490_0_0j10
private theorem n3491_0_0j0 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t0
private theorem n3491_0_0j1 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t1
private theorem n3491_0_0j2 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t2
private theorem n3491_0_0j3 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t3
private theorem n3491_0_0j5 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t5
private theorem n3491_0_0j6 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3491_0_0v (fun _ => activeSpan125) n3491_0_0t6
private theorem n3491_0_0j7 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t7
private theorem n3491_0_0j8 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t8
private theorem n3491_0_0j9 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3491_0_0v (by simp) n3491_0_0t9
private theorem n3491_0_0j4 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3491_valid endpointValue3492_valid endpointPass3491_4
private theorem n3491_0_0j10 : SpanFeatureComponent (atomOwner ⟨3491,by decide⟩) 125 (⟨869491,1382400,by decide,by decide⟩ : ℚ) (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3491_valid endpointValue3492_valid endpointPass3491_10
theorem atomReplay3491 : Numerics.SpanFeatureBounds (atomOwner ⟨3491,by decide⟩) (atomSpan ⟨3491,by decide⟩) (atomLeft ⟨3491,by decide⟩) (atomRight ⟨3491,by decide⟩) := by
  have hs : atomSpan ⟨3491,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3491,by decide⟩ = (⟨869491,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3491,by decide⟩ = (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3491_0_0j0
  · exact n3491_0_0j1
  · exact n3491_0_0j2
  · exact n3491_0_0j3
  · exact n3491_0_0j4
  · exact n3491_0_0j5
  · exact n3491_0_0j6
  · exact n3491_0_0j7
  · exact n3491_0_0j8
  · exact n3491_0_0j9
  · exact n3491_0_0j10
private theorem n3492_0_0j0 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t0
private theorem n3492_0_0j1 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t1
private theorem n3492_0_0j2 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t2
private theorem n3492_0_0j3 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t3
private theorem n3492_0_0j5 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t5
private theorem n3492_0_0j6 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3492_0_0v (fun _ => activeSpan125) n3492_0_0t6
private theorem n3492_0_0j7 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t7
private theorem n3492_0_0j8 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t8
private theorem n3492_0_0j9 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3492_0_0v (by simp) n3492_0_0t9
private theorem n3492_0_0j4 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3492_valid endpointValue3493_valid endpointPass3492_4
private theorem n3492_0_0j10 : SpanFeatureComponent (atomOwner ⟨3492,by decide⟩) 125 (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) (⟨131908381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3492_valid endpointValue3493_valid endpointPass3492_10
theorem atomReplay3492 : Numerics.SpanFeatureBounds (atomOwner ⟨3492,by decide⟩) (atomSpan ⟨3492,by decide⟩) (atomLeft ⟨3492,by decide⟩) (atomRight ⟨3492,by decide⟩) := by
  have hs : atomSpan ⟨3492,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3492,by decide⟩ = (⟨1139673847,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3492,by decide⟩ = (⟨131908381,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3492_0_0j0
  · exact n3492_0_0j1
  · exact n3492_0_0j2
  · exact n3492_0_0j3
  · exact n3492_0_0j4
  · exact n3492_0_0j5
  · exact n3492_0_0j6
  · exact n3492_0_0j7
  · exact n3492_0_0j8
  · exact n3492_0_0j9
  · exact n3492_0_0j10
private theorem n3493_0_0j0 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t0
private theorem n3493_0_0j1 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t1
private theorem n3493_0_0j2 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t2
private theorem n3493_0_0j3 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t3
private theorem n3493_0_0j5 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t5
private theorem n3493_0_0j6 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3493_0_0v (fun _ => activeSpan125) n3493_0_0t6
private theorem n3493_0_0j7 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t7
private theorem n3493_0_0j8 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t8
private theorem n3493_0_0j9 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3493_0_0v (by simp) n3493_0_0t9
private theorem n3493_0_0j4 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3493_valid endpointValue3494_valid endpointPass3493_4
private theorem n3493_0_0j10 : SpanFeatureComponent (atomOwner ⟨3493,by decide⟩) 125 (⟨131908381,209715200,by decide,by decide⟩ : ℚ) (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3493_valid endpointValue3494_valid endpointPass3493_10
theorem atomReplay3493 : Numerics.SpanFeatureBounds (atomOwner ⟨3493,by decide⟩) (atomSpan ⟨3493,by decide⟩) (atomLeft ⟨3493,by decide⟩) (atomRight ⟨3493,by decide⟩) := by
  have hs : atomSpan ⟨3493,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3493,by decide⟩ = (⟨131908381,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3493,by decide⟩ = (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3493_0_0j0
  · exact n3493_0_0j1
  · exact n3493_0_0j2
  · exact n3493_0_0j3
  · exact n3493_0_0j4
  · exact n3493_0_0j5
  · exact n3493_0_0j6
  · exact n3493_0_0j7
  · exact n3493_0_0j8
  · exact n3493_0_0j9
  · exact n3493_0_0j10
private theorem n3494_0_0j0 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t0
private theorem n3494_0_0j1 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t1
private theorem n3494_0_0j2 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t2
private theorem n3494_0_0j3 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t3
private theorem n3494_0_0j5 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t5
private theorem n3494_0_0j6 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3494_0_0v (fun _ => activeSpan125) n3494_0_0t6
private theorem n3494_0_0j7 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t7
private theorem n3494_0_0j8 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t8
private theorem n3494_0_0j9 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3494_0_0v (by simp) n3494_0_0t9
private theorem n3494_0_0j4 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3494_valid endpointValue3495_valid endpointPass3494_4
private theorem n3494_0_0j10 : SpanFeatureComponent (atomOwner ⟨3494,by decide⟩) 125 (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) (⟨445202119,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3494_valid endpointValue3495_valid endpointPass3494_10
theorem atomReplay3494 : Numerics.SpanFeatureBounds (atomOwner ⟨3494,by decide⟩) (atomSpan ⟨3494,by decide⟩) (atomLeft ⟨3494,by decide⟩) (atomRight ⟨3494,by decide⟩) := by
  have hs : atomSpan ⟨3494,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3494,by decide⟩ = (⟨5698514689,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3494,by decide⟩ = (⟨445202119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3494_0_0j0
  · exact n3494_0_0j1
  · exact n3494_0_0j2
  · exact n3494_0_0j3
  · exact n3494_0_0j4
  · exact n3494_0_0j5
  · exact n3494_0_0j6
  · exact n3494_0_0j7
  · exact n3494_0_0j8
  · exact n3494_0_0j9
  · exact n3494_0_0j10
private theorem n3495_0_0j0 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t0
private theorem n3495_0_0j1 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t1
private theorem n3495_0_0j2 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t2
private theorem n3495_0_0j3 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t3
private theorem n3495_0_0j5 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t5
private theorem n3495_0_0j6 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3495_0_0v (fun _ => activeSpan125) n3495_0_0t6
private theorem n3495_0_0j7 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t7
private theorem n3495_0_0j8 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t8
private theorem n3495_0_0j9 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3495_0_0v (by simp) n3495_0_0t9
private theorem n3495_0_0j4 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3495_valid endpointValue3496_valid endpointPass3495_4
private theorem n3495_0_0j10 : SpanFeatureComponent (atomOwner ⟨3495,by decide⟩) 125 (⟨445202119,707788800,by decide,by decide⟩ : ℚ) (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3495_valid endpointValue3496_valid endpointPass3495_10
theorem atomReplay3495 : Numerics.SpanFeatureBounds (atomOwner ⟨3495,by decide⟩) (atomSpan ⟨3495,by decide⟩) (atomLeft ⟨3495,by decide⟩) (atomRight ⟨3495,by decide⟩) := by
  have hs : atomSpan ⟨3495,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3495,by decide⟩ = (⟨445202119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3495,by decide⟩ = (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3495_0_0j0
  · exact n3495_0_0j1
  · exact n3495_0_0j2
  · exact n3495_0_0j3
  · exact n3495_0_0j4
  · exact n3495_0_0j5
  · exact n3495_0_0j6
  · exact n3495_0_0j7
  · exact n3495_0_0j8
  · exact n3495_0_0j9
  · exact n3495_0_0j10
private theorem n3496_0_0j0 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t0
private theorem n3496_0_0j1 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t1
private theorem n3496_0_0j2 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t2
private theorem n3496_0_0j3 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t3
private theorem n3496_0_0j5 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t5
private theorem n3496_0_0j6 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3496_0_0v (fun _ => activeSpan125) n3496_0_0t6
private theorem n3496_0_0j7 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t7
private theorem n3496_0_0j8 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t8
private theorem n3496_0_0j9 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3496_0_0v (by simp) n3496_0_0t9
private theorem n3496_0_0j4 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3496_valid endpointValue3497_valid endpointPass3496_4
private theorem n3496_0_0j10 : SpanFeatureComponent (atomOwner ⟨3496,by decide⟩) 125 (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) (⟨142468285,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3496_valid endpointValue3497_valid endpointPass3496_10
theorem atomReplay3496 : Numerics.SpanFeatureBounds (atomOwner ⟨3496,by decide⟩) (atomSpan ⟨3496,by decide⟩) (atomLeft ⟨3496,by decide⟩) (atomRight ⟨3496,by decide⟩) := by
  have hs : atomSpan ⟨3496,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3496,by decide⟩ = (⟨1055307289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3496,by decide⟩ = (⟨142468285,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3496_0_0j0
  · exact n3496_0_0j1
  · exact n3496_0_0j2
  · exact n3496_0_0j3
  · exact n3496_0_0j4
  · exact n3496_0_0j5
  · exact n3496_0_0j6
  · exact n3496_0_0j7
  · exact n3496_0_0j8
  · exact n3496_0_0j9
  · exact n3496_0_0j10
private theorem n3497_0_0j0 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t0
private theorem n3497_0_0j1 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t1
private theorem n3497_0_0j2 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t2
private theorem n3497_0_0j3 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t3
private theorem n3497_0_0j5 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t5
private theorem n3497_0_0j6 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3497_0_0v (fun _ => activeSpan125) n3497_0_0t6
private theorem n3497_0_0j7 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t7
private theorem n3497_0_0j8 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t8
private theorem n3497_0_0j9 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3497_0_0v (by simp) n3497_0_0t9
private theorem n3497_0_0j4 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3497_valid endpointValue3498_valid endpointPass3497_4
private theorem n3497_0_0j10 : SpanFeatureComponent (atomOwner ⟨3497,by decide⟩) 125 (⟨142468285,226492416,by decide,by decide⟩ : ℚ) (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3497_valid endpointValue3498_valid endpointPass3497_10
theorem atomReplay3497 : Numerics.SpanFeatureBounds (atomOwner ⟨3497,by decide⟩) (atomSpan ⟨3497,by decide⟩) (atomLeft ⟨3497,by decide⟩) (atomRight ⟨3497,by decide⟩) := by
  have hs : atomSpan ⟨3497,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3497,by decide⟩ = (⟨142468285,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3497,by decide⟩ = (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3497_0_0j0
  · exact n3497_0_0j1
  · exact n3497_0_0j2
  · exact n3497_0_0j3
  · exact n3497_0_0j4
  · exact n3497_0_0j5
  · exact n3497_0_0j6
  · exact n3497_0_0j7
  · exact n3497_0_0j8
  · exact n3497_0_0j9
  · exact n3497_0_0j10
private theorem n3498_0_0j0 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t0
private theorem n3498_0_0j1 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t1
private theorem n3498_0_0j2 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t2
private theorem n3498_0_0j3 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t3
private theorem n3498_0_0j5 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t5
private theorem n3498_0_0j6 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3498_0_0v (fun _ => activeSpan125) n3498_0_0t6
private theorem n3498_0_0j7 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t7
private theorem n3498_0_0j8 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t8
private theorem n3498_0_0j9 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3498_0_0v (by simp) n3498_0_0t9
private theorem n3498_0_0j4 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3498_valid endpointValue3499_valid endpointPass3498_4
private theorem n3498_0_0j10 : SpanFeatureComponent (atomOwner ⟨3498,by decide⟩) 125 (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) (⟨82449,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3498_valid endpointValue3499_valid endpointPass3498_10
theorem atomReplay3498 : Numerics.SpanFeatureBounds (atomOwner ⟨3498,by decide⟩) (atomSpan ⟨3498,by decide⟩) (atomLeft ⟨3498,by decide⟩) (atomRight ⟨3498,by decide⟩) := by
  have hs : atomSpan ⟨3498,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3498,by decide⟩ = (⟨28494016201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3498,by decide⟩ = (⟨82449,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3498_0_0j0
  · exact n3498_0_0j1
  · exact n3498_0_0j2
  · exact n3498_0_0j3
  · exact n3498_0_0j4
  · exact n3498_0_0j5
  · exact n3498_0_0j6
  · exact n3498_0_0j7
  · exact n3498_0_0j8
  · exact n3498_0_0j9
  · exact n3498_0_0j10
private theorem n3499_0_0j0 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t0
private theorem n3499_0_0j1 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t1
private theorem n3499_0_0j2 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t2
private theorem n3499_0_0j3 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t3
private theorem n3499_0_0j5 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t5
private theorem n3499_0_0j6 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3499_0_0v (fun _ => activeSpan125) n3499_0_0t6
private theorem n3499_0_0j7 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t7
private theorem n3499_0_0j8 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t8
private theorem n3499_0_0j9 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3499_0_0v (by simp) n3499_0_0t9
private theorem n3499_0_0j4 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3499_valid endpointValue3500_valid endpointPass3499_4
private theorem n3499_0_0j10 : SpanFeatureComponent (atomOwner ⟨3499,by decide⟩) 125 (⟨82449,131072,by decide,by decide⟩ : ℚ) (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3499_valid endpointValue3500_valid endpointPass3499_10
theorem atomReplay3499 : Numerics.SpanFeatureBounds (atomOwner ⟨3499,by decide⟩) (atomSpan ⟨3499,by decide⟩) (atomLeft ⟨3499,by decide⟩) (atomRight ⟨3499,by decide⟩) := by
  have hs : atomSpan ⟨3499,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3499,by decide⟩ = (⟨82449,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3499,by decide⟩ = (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3499_0_0j0
  · exact n3499_0_0j1
  · exact n3499_0_0j2
  · exact n3499_0_0j3
  · exact n3499_0_0j4
  · exact n3499_0_0j5
  · exact n3499_0_0j6
  · exact n3499_0_0j7
  · exact n3499_0_0j8
  · exact n3499_0_0j9
  · exact n3499_0_0j10
private theorem n3500_0_0j0 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t0
private theorem n3500_0_0j1 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t1
private theorem n3500_0_0j2 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t2
private theorem n3500_0_0j3 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t3
private theorem n3500_0_0j5 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t5
private theorem n3500_0_0j6 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3500_0_0v (fun _ => activeSpan125) n3500_0_0t6
private theorem n3500_0_0j7 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t7
private theorem n3500_0_0j8 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t8
private theorem n3500_0_0j9 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3500_0_0v (by simp) n3500_0_0t9
private theorem n3500_0_0j4 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3500_valid endpointValue3501_valid endpointPass3500_4
private theorem n3500_0_0j10 : SpanFeatureComponent (atomOwner ⟨3500,by decide⟩) 125 (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3500_valid endpointValue3501_valid endpointPass3500_10
theorem atomReplay3500 : Numerics.SpanFeatureBounds (atomOwner ⟨3500,by decide⟩) (atomSpan ⟨3500,by decide⟩) (atomLeft ⟨3500,by decide⟩) (atomRight ⟨3500,by decide⟩) := by
  have hs : atomSpan ⟨3500,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3500,by decide⟩ = (⟨28494731591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3500,by decide⟩ = (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3500_0_0j0
  · exact n3500_0_0j1
  · exact n3500_0_0j2
  · exact n3500_0_0j3
  · exact n3500_0_0j4
  · exact n3500_0_0j5
  · exact n3500_0_0j6
  · exact n3500_0_0j7
  · exact n3500_0_0j8
  · exact n3500_0_0j9
  · exact n3500_0_0j10
private theorem n3501_0_0j0 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t0
private theorem n3501_0_0j1 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t1
private theorem n3501_0_0j2 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t2
private theorem n3501_0_0j3 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t3
private theorem n3501_0_0j5 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t5
private theorem n3501_0_0j6 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3501_0_0v (fun _ => activeSpan125) n3501_0_0t6
private theorem n3501_0_0j7 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t7
private theorem n3501_0_0j8 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t8
private theorem n3501_0_0j9 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3501_0_0v (by simp) n3501_0_0t9
private theorem n3501_0_0j4 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3501_valid endpointValue3502_valid endpointPass3501_4
private theorem n3501_0_0j10 : SpanFeatureComponent (atomOwner ⟨3501,by decide⟩) 125 (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) (⟨42215471,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3501_valid endpointValue3502_valid endpointPass3501_10
theorem atomReplay3501 : Numerics.SpanFeatureBounds (atomOwner ⟨3501,by decide⟩) (atomSpan ⟨3501,by decide⟩) (atomLeft ⟨3501,by decide⟩) (atomRight ⟨3501,by decide⟩) := by
  have hs : atomSpan ⟨3501,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3501,by decide⟩ = (⟨3561885971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3501,by decide⟩ = (⟨42215471,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3501_0_0j0
  · exact n3501_0_0j1
  · exact n3501_0_0j2
  · exact n3501_0_0j3
  · exact n3501_0_0j4
  · exact n3501_0_0j5
  · exact n3501_0_0j6
  · exact n3501_0_0j7
  · exact n3501_0_0j8
  · exact n3501_0_0j9
  · exact n3501_0_0j10
private theorem n3502_0_0j0 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t0
private theorem n3502_0_0j1 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t1
private theorem n3502_0_0j2 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t2
private theorem n3502_0_0j3 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t3
private theorem n3502_0_0j5 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t5
private theorem n3502_0_0j6 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3502_0_0v (fun _ => activeSpan125) n3502_0_0t6
private theorem n3502_0_0j7 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t7
private theorem n3502_0_0j8 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t8
private theorem n3502_0_0j9 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3502_0_0v (by simp) n3502_0_0t9
private theorem n3502_0_0j4 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3502_valid endpointValue3503_valid endpointPass3502_4
private theorem n3502_0_0j10 : SpanFeatureComponent (atomOwner ⟨3502,by decide⟩) 125 (⟨42215471,67108864,by decide,by decide⟩ : ℚ) (⟨445246829,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3502_valid endpointValue3503_valid endpointPass3502_10
theorem atomReplay3502 : Numerics.SpanFeatureBounds (atomOwner ⟨3502,by decide⟩) (atomSpan ⟨3502,by decide⟩) (atomLeft ⟨3502,by decide⟩) (atomRight ⟨3502,by decide⟩) := by
  have hs : atomSpan ⟨3502,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3502,by decide⟩ = (⟨42215471,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3502,by decide⟩ = (⟨445246829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3502_0_0j0
  · exact n3502_0_0j1
  · exact n3502_0_0j2
  · exact n3502_0_0j3
  · exact n3502_0_0j4
  · exact n3502_0_0j5
  · exact n3502_0_0j6
  · exact n3502_0_0j7
  · exact n3502_0_0j8
  · exact n3502_0_0j9
  · exact n3502_0_0j10
private theorem n3503_0_0j0 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t0
private theorem n3503_0_0j1 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t1
private theorem n3503_0_0j2 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t2
private theorem n3503_0_0j3 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t3
private theorem n3503_0_0j5 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t5
private theorem n3503_0_0j6 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3503_0_0v (fun _ => activeSpan125) n3503_0_0t6
private theorem n3503_0_0j7 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t7
private theorem n3503_0_0j8 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t8
private theorem n3503_0_0j9 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3503_0_0v (by simp) n3503_0_0t9
private theorem n3503_0_0j4 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3503_valid endpointValue3504_valid endpointPass3503_4
private theorem n3503_0_0j10 : SpanFeatureComponent (atomOwner ⟨3503,by decide⟩) 125 (⟨445246829,707788800,by decide,by decide⟩ : ℚ) (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3503_valid endpointValue3504_valid endpointPass3503_10
theorem atomReplay3503 : Numerics.SpanFeatureBounds (atomOwner ⟨3503,by decide⟩) (atomSpan ⟨3503,by decide⟩) (atomLeft ⟨3503,by decide⟩) (atomRight ⟨3503,by decide⟩) := by
  have hs : atomSpan ⟨3503,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3503,by decide⟩ = (⟨445246829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3503,by decide⟩ = (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3503_0_0j0
  · exact n3503_0_0j1
  · exact n3503_0_0j2
  · exact n3503_0_0j3
  · exact n3503_0_0j4
  · exact n3503_0_0j5
  · exact n3503_0_0j6
  · exact n3503_0_0j7
  · exact n3503_0_0j8
  · exact n3503_0_0j9
  · exact n3503_0_0j10
private theorem n3504_0_0j0 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t0
private theorem n3504_0_0j1 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t1
private theorem n3504_0_0j2 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t2
private theorem n3504_0_0j3 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t3
private theorem n3504_0_0j5 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t5
private theorem n3504_0_0j6 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3504_0_0v (fun _ => activeSpan125) n3504_0_0t6
private theorem n3504_0_0j7 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t7
private theorem n3504_0_0j8 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t8
private theorem n3504_0_0j9 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3504_0_0v (by simp) n3504_0_0t9
private theorem n3504_0_0j4 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3504_valid endpointValue3505_valid endpointPass3504_4
private theorem n3504_0_0j10 : SpanFeatureComponent (atomOwner ⟨3504,by decide⟩) 125 (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) (⟨131928251,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3504_valid endpointValue3505_valid endpointPass3504_10
theorem atomReplay3504 : Numerics.SpanFeatureBounds (atomOwner ⟨3504,by decide⟩) (atomSpan ⟨3504,by decide⟩) (atomLeft ⟨3504,by decide⟩) (atomRight ⟨3504,by decide⟩) := by
  have hs : atomSpan ⟨3504,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3504,by decide⟩ = (⟨5699230031,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3504,by decide⟩ = (⟨131928251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3504_0_0j0
  · exact n3504_0_0j1
  · exact n3504_0_0j2
  · exact n3504_0_0j3
  · exact n3504_0_0j4
  · exact n3504_0_0j5
  · exact n3504_0_0j6
  · exact n3504_0_0j7
  · exact n3504_0_0j8
  · exact n3504_0_0j9
  · exact n3504_0_0j10
private theorem n3505_0_0j0 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t0
private theorem n3505_0_0j1 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t1
private theorem n3505_0_0j2 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t2
private theorem n3505_0_0j3 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t3
private theorem n3505_0_0j5 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t5
private theorem n3505_0_0j6 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3505_0_0v (fun _ => activeSpan125) n3505_0_0t6
private theorem n3505_0_0j7 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t7
private theorem n3505_0_0j8 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t8
private theorem n3505_0_0j9 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3505_0_0v (by simp) n3505_0_0t9
private theorem n3505_0_0j4 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3505_valid endpointValue3506_valid endpointPass3505_4
private theorem n3505_0_0j10 : SpanFeatureComponent (atomOwner ⟨3505,by decide⟩) 125 (⟨131928251,209715200,by decide,by decide⟩ : ℚ) (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3505_valid endpointValue3506_valid endpointPass3505_10
theorem atomReplay3505 : Numerics.SpanFeatureBounds (atomOwner ⟨3505,by decide⟩) (atomSpan ⟨3505,by decide⟩) (atomLeft ⟨3505,by decide⟩) (atomRight ⟨3505,by decide⟩) := by
  have hs : atomSpan ⟨3505,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3505,by decide⟩ = (⟨131928251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3505,by decide⟩ = (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3505_0_0j0
  · exact n3505_0_0j1
  · exact n3505_0_0j2
  · exact n3505_0_0j3
  · exact n3505_0_0j4
  · exact n3505_0_0j5
  · exact n3505_0_0j6
  · exact n3505_0_0j7
  · exact n3505_0_0j8
  · exact n3505_0_0j9
  · exact n3505_0_0j10
private theorem n3506_0_0j0 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t0
private theorem n3506_0_0j1 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t1
private theorem n3506_0_0j2 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t2
private theorem n3506_0_0j3 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t3
private theorem n3506_0_0j5 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t5
private theorem n3506_0_0j6 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3506_0_0v (fun _ => activeSpan125) n3506_0_0t6
private theorem n3506_0_0j7 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t7
private theorem n3506_0_0j8 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t8
private theorem n3506_0_0j9 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3506_0_0v (by simp) n3506_0_0t9
private theorem n3506_0_0j4 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3506_valid endpointValue3507_valid endpointPass3506_4
private theorem n3506_0_0j10 : SpanFeatureComponent (atomOwner ⟨3506,by decide⟩) 125 (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) (⟨278293,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3506_valid endpointValue3507_valid endpointPass3506_10
theorem atomReplay3506 : Numerics.SpanFeatureBounds (atomOwner ⟨3506,by decide⟩) (atomSpan ⟨3506,by decide⟩) (atomLeft ⟨3506,by decide⟩) (atomRight ⟨3506,by decide⟩) := by
  have hs : atomSpan ⟨3506,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3506,by decide⟩ = (⟨28496853233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3506,by decide⟩ = (⟨278293,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3506_0_0j0
  · exact n3506_0_0j1
  · exact n3506_0_0j2
  · exact n3506_0_0j3
  · exact n3506_0_0j4
  · exact n3506_0_0j5
  · exact n3506_0_0j6
  · exact n3506_0_0j7
  · exact n3506_0_0j8
  · exact n3506_0_0j9
  · exact n3506_0_0j10
private theorem n3507_0_0j0 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t0
private theorem n3507_0_0j1 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t1
private theorem n3507_0_0j2 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t2
private theorem n3507_0_0j3 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t3
private theorem n3507_0_0j5 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t5
private theorem n3507_0_0j6 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3507_0_0v (fun _ => activeSpan125) n3507_0_0t6
private theorem n3507_0_0j7 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t7
private theorem n3507_0_0j8 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t8
private theorem n3507_0_0j9 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3507_0_0v (by simp) n3507_0_0t9
private theorem n3507_0_0j4 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3507_valid endpointValue3508_valid endpointPass3507_4
private theorem n3507_0_0j10 : SpanFeatureComponent (atomOwner ⟨3507,by decide⟩) 125 (⟨278293,442368,by decide,by decide⟩ : ℚ) (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3507_valid endpointValue3508_valid endpointPass3507_10
theorem atomReplay3507 : Numerics.SpanFeatureBounds (atomOwner ⟨3507,by decide⟩) (atomSpan ⟨3507,by decide⟩) (atomLeft ⟨3507,by decide⟩) (atomRight ⟨3507,by decide⟩) := by
  have hs : atomSpan ⟨3507,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3507,by decide⟩ = (⟨278293,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3507,by decide⟩ = (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3507_0_0j0
  · exact n3507_0_0j1
  · exact n3507_0_0j2
  · exact n3507_0_0j3
  · exact n3507_0_0j4
  · exact n3507_0_0j5
  · exact n3507_0_0j6
  · exact n3507_0_0j7
  · exact n3507_0_0j8
  · exact n3507_0_0j9
  · exact n3507_0_0j10
private theorem n3508_0_0j0 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t0
private theorem n3508_0_0j1 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t1
private theorem n3508_0_0j2 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t2
private theorem n3508_0_0j3 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t3
private theorem n3508_0_0j5 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t5
private theorem n3508_0_0j6 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3508_0_0v (fun _ => activeSpan125) n3508_0_0t6
private theorem n3508_0_0j7 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t7
private theorem n3508_0_0j8 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t8
private theorem n3508_0_0j9 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3508_0_0v (by simp) n3508_0_0t9
private theorem n3508_0_0j4 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3508_valid endpointValue3509_valid endpointPass3508_4
private theorem n3508_0_0j10 : SpanFeatureComponent (atomOwner ⟨3508,by decide⟩) 125 (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3508_valid endpointValue3509_valid endpointPass3508_10
theorem atomReplay3508 : Numerics.SpanFeatureBounds (atomOwner ⟨3508,by decide⟩) (atomSpan ⟨3508,by decide⟩) (atomLeft ⟨3508,by decide⟩) (atomRight ⟨3508,by decide⟩) := by
  have hs : atomSpan ⟨3508,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3508,by decide⟩ = (⟨1055464893,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3508,by decide⟩ = (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3508_0_0j0
  · exact n3508_0_0j1
  · exact n3508_0_0j2
  · exact n3508_0_0j3
  · exact n3508_0_0j4
  · exact n3508_0_0j5
  · exact n3508_0_0j6
  · exact n3508_0_0j7
  · exact n3508_0_0j8
  · exact n3508_0_0j9
  · exact n3508_0_0j10
private theorem n3509_0_0j0 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t0
private theorem n3509_0_0j1 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t1
private theorem n3509_0_0j2 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t2
private theorem n3509_0_0j3 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t3
private theorem n3509_0_0j5 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t5
private theorem n3509_0_0j6 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3509_0_0v (fun _ => activeSpan125) n3509_0_0t6
private theorem n3509_0_0j7 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t7
private theorem n3509_0_0j8 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t8
private theorem n3509_0_0j9 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3509_0_0v (by simp) n3509_0_0t9
private theorem n3509_0_0j4 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3509_valid endpointValue3510_valid endpointPass3509_4
private theorem n3509_0_0j10 : SpanFeatureComponent (atomOwner ⟨3509,by decide⟩) 125 (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3509_valid endpointValue3510_valid endpointPass3509_10
theorem atomReplay3509 : Numerics.SpanFeatureBounds (atomOwner ⟨3509,by decide⟩) (atomSpan ⟨3509,by decide⟩) (atomLeft ⟨3509,by decide⟩) (atomRight ⟨3509,by decide⟩) := by
  have hs : atomSpan ⟨3509,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3509,by decide⟩ = (⟨712447499,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3509,by decide⟩ = (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3509_0_0j0
  · exact n3509_0_0j1
  · exact n3509_0_0j2
  · exact n3509_0_0j3
  · exact n3509_0_0j4
  · exact n3509_0_0j5
  · exact n3509_0_0j6
  · exact n3509_0_0j7
  · exact n3509_0_0j8
  · exact n3509_0_0j9
  · exact n3509_0_0j10
private theorem n3510_0_0j0 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t0
private theorem n3510_0_0j1 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t1
private theorem n3510_0_0j2 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t2
private theorem n3510_0_0j3 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t3
private theorem n3510_0_0j5 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t5
private theorem n3510_0_0j6 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3510_0_0v (fun _ => activeSpan125) n3510_0_0t6
private theorem n3510_0_0j7 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t7
private theorem n3510_0_0j8 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t8
private theorem n3510_0_0j9 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3510_0_0v (by simp) n3510_0_0t9
private theorem n3510_0_0j4 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3510_valid endpointValue3511_valid endpointPass3510_4
private theorem n3510_0_0j10 : SpanFeatureComponent (atomOwner ⟨3510,by decide⟩) 125 (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) (⟨16492241,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3510_valid endpointValue3511_valid endpointPass3510_10
theorem atomReplay3510 : Numerics.SpanFeatureBounds (atomOwner ⟨3510,by decide⟩) (atomSpan ⟨3510,by decide⟩) (atomLeft ⟨3510,by decide⟩) (atomRight ⟨3510,by decide⟩) := by
  have hs : atomSpan ⟨3510,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3510,by decide⟩ = (⟨28498246741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3510,by decide⟩ = (⟨16492241,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3510_0_0j0
  · exact n3510_0_0j1
  · exact n3510_0_0j2
  · exact n3510_0_0j3
  · exact n3510_0_0j4
  · exact n3510_0_0j5
  · exact n3510_0_0j6
  · exact n3510_0_0j7
  · exact n3510_0_0j8
  · exact n3510_0_0j9
  · exact n3510_0_0j10
private theorem n3511_0_0j0 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t0
private theorem n3511_0_0j1 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t1
private theorem n3511_0_0j2 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t2
private theorem n3511_0_0j3 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t3
private theorem n3511_0_0j5 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t5
private theorem n3511_0_0j6 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3511_0_0v (fun _ => activeSpan125) n3511_0_0t6
private theorem n3511_0_0j7 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t7
private theorem n3511_0_0j8 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t8
private theorem n3511_0_0j9 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3511_0_0v (by simp) n3511_0_0t9
private theorem n3511_0_0j4 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3511_valid endpointValue3512_valid endpointPass3511_4
private theorem n3511_0_0j10 : SpanFeatureComponent (atomOwner ⟨3511,by decide⟩) 125 (⟨16492241,26214400,by decide,by decide⟩ : ℚ) (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3511_valid endpointValue3512_valid endpointPass3511_10
theorem atomReplay3511 : Numerics.SpanFeatureBounds (atomOwner ⟨3511,by decide⟩) (atomSpan ⟨3511,by decide⟩) (atomLeft ⟨3511,by decide⟩) (atomRight ⟨3511,by decide⟩) := by
  have hs : atomSpan ⟨3511,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3511,by decide⟩ = (⟨16492241,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3511,by decide⟩ = (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3511_0_0j0
  · exact n3511_0_0j1
  · exact n3511_0_0j2
  · exact n3511_0_0j3
  · exact n3511_0_0j4
  · exact n3511_0_0j5
  · exact n3511_0_0j6
  · exact n3511_0_0j7
  · exact n3511_0_0j8
  · exact n3511_0_0j9
  · exact n3511_0_0j10
private theorem n3512_0_0j0 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t0
private theorem n3512_0_0j1 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t1
private theorem n3512_0_0j2 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t2
private theorem n3512_0_0j3 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t3
private theorem n3512_0_0j5 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t5
private theorem n3512_0_0j6 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3512_0_0v (fun _ => activeSpan125) n3512_0_0t6
private theorem n3512_0_0j7 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t7
private theorem n3512_0_0j8 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t8
private theorem n3512_0_0j9 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3512_0_0v (by simp) n3512_0_0t9
private theorem n3512_0_0j4 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3512_valid endpointValue3513_valid endpointPass3512_4
private theorem n3512_0_0j10 : SpanFeatureComponent (atomOwner ⟨3512,by decide⟩) 125 (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3512_valid endpointValue3513_valid endpointPass3512_10
theorem atomReplay3512 : Numerics.SpanFeatureBounds (atomOwner ⟨3512,by decide⟩) (atomSpan ⟨3512,by decide⟩) (atomLeft ⟨3512,by decide⟩) (atomRight ⟨3512,by decide⟩) := by
  have hs : atomSpan ⟨3512,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3512,by decide⟩ = (⟨1139957483,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3512,by decide⟩ = (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3512_0_0j0
  · exact n3512_0_0j1
  · exact n3512_0_0j2
  · exact n3512_0_0j3
  · exact n3512_0_0j4
  · exact n3512_0_0j5
  · exact n3512_0_0j6
  · exact n3512_0_0j7
  · exact n3512_0_0j8
  · exact n3512_0_0j9
  · exact n3512_0_0j10
private theorem n3513_0_0j0 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t0
private theorem n3513_0_0j1 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t1
private theorem n3513_0_0j2 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t2
private theorem n3513_0_0j3 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t3
private theorem n3513_0_0j5 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t5
private theorem n3513_0_0j6 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3513_0_0v (fun _ => activeSpan125) n3513_0_0t6
private theorem n3513_0_0j7 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t7
private theorem n3513_0_0j8 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t8
private theorem n3513_0_0j9 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3513_0_0v (by simp) n3513_0_0t9
private theorem n3513_0_0j4 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3513_valid endpointValue3514_valid endpointPass3513_4
private theorem n3513_0_0j10 : SpanFeatureComponent (atomOwner ⟨3513,by decide⟩) 125 (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) (⟨211108319,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3513_valid endpointValue3514_valid endpointPass3513_10
theorem atomReplay3513 : Numerics.SpanFeatureBounds (atomOwner ⟨3513,by decide⟩) (atomSpan ⟨3513,by decide⟩) (atomLeft ⟨3513,by decide⟩) (atomRight ⟨3513,by decide⟩) := by
  have hs : atomSpan ⟨3513,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3513,by decide⟩ = (⟨3562410077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3513,by decide⟩ = (⟨211108319,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3513_0_0j0
  · exact n3513_0_0j1
  · exact n3513_0_0j2
  · exact n3513_0_0j3
  · exact n3513_0_0j4
  · exact n3513_0_0j5
  · exact n3513_0_0j6
  · exact n3513_0_0j7
  · exact n3513_0_0j8
  · exact n3513_0_0j9
  · exact n3513_0_0j10
private theorem n3514_0_0j0 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t0
private theorem n3514_0_0j1 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t1
private theorem n3514_0_0j2 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t2
private theorem n3514_0_0j3 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t3
private theorem n3514_0_0j5 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t5
private theorem n3514_0_0j6 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3514_0_0v (fun _ => activeSpan125) n3514_0_0t6
private theorem n3514_0_0j7 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t7
private theorem n3514_0_0j8 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t8
private theorem n3514_0_0j9 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3514_0_0v (by simp) n3514_0_0t9
private theorem n3514_0_0j4 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3514_valid endpointValue3515_valid endpointPass3514_4
private theorem n3514_0_0j10 : SpanFeatureComponent (atomOwner ⟨3514,by decide⟩) 125 (⟨211108319,335544320,by decide,by decide⟩ : ℚ) (⟨55663993,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3514_valid endpointValue3515_valid endpointPass3514_10
theorem atomReplay3514 : Numerics.SpanFeatureBounds (atomOwner ⟨3514,by decide⟩) (atomSpan ⟨3514,by decide⟩) (atomLeft ⟨3514,by decide⟩) (atomRight ⟨3514,by decide⟩) := by
  have hs : atomSpan ⟨3514,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3514,by decide⟩ = (⟨211108319,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3514,by decide⟩ = (⟨55663993,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3514_0_0j0
  · exact n3514_0_0j1
  · exact n3514_0_0j2
  · exact n3514_0_0j3
  · exact n3514_0_0j4
  · exact n3514_0_0j5
  · exact n3514_0_0j6
  · exact n3514_0_0j7
  · exact n3514_0_0j8
  · exact n3514_0_0j9
  · exact n3514_0_0j10
private theorem n3515_0_0j0 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t0
private theorem n3515_0_0j1 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t1
private theorem n3515_0_0j2 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t2
private theorem n3515_0_0j3 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t3
private theorem n3515_0_0j5 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t5
private theorem n3515_0_0j6 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3515_0_0v (fun _ => activeSpan125) n3515_0_0t6
private theorem n3515_0_0j7 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t7
private theorem n3515_0_0j8 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t8
private theorem n3515_0_0j9 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3515_0_0v (by simp) n3515_0_0t9
private theorem n3515_0_0j4 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3515_valid endpointValue3516_valid endpointPass3515_4
private theorem n3515_0_0j10 : SpanFeatureComponent (atomOwner ⟨3515,by decide⟩) 125 (⟨55663993,88473600,by decide,by decide⟩ : ℚ) (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3515_valid endpointValue3516_valid endpointPass3515_10
theorem atomReplay3515 : Numerics.SpanFeatureBounds (atomOwner ⟨3515,by decide⟩) (atomSpan ⟨3515,by decide⟩) (atomLeft ⟨3515,by decide⟩) (atomRight ⟨3515,by decide⟩) := by
  have hs : atomSpan ⟨3515,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3515,by decide⟩ = (⟨55663993,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3515,by decide⟩ = (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3515_0_0j0
  · exact n3515_0_0j1
  · exact n3515_0_0j2
  · exact n3515_0_0j3
  · exact n3515_0_0j4
  · exact n3515_0_0j5
  · exact n3515_0_0j6
  · exact n3515_0_0j7
  · exact n3515_0_0j8
  · exact n3515_0_0j9
  · exact n3515_0_0j10
private theorem n3516_0_0j0 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t0
private theorem n3516_0_0j1 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t1
private theorem n3516_0_0j2 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t2
private theorem n3516_0_0j3 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t3
private theorem n3516_0_0j5 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t5
private theorem n3516_0_0j6 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3516_0_0v (fun _ => activeSpan125) n3516_0_0t6
private theorem n3516_0_0j7 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t7
private theorem n3516_0_0j8 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t8
private theorem n3516_0_0j9 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3516_0_0v (by simp) n3516_0_0t9
private theorem n3516_0_0j4 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3516_valid endpointValue3517_valid endpointPass3516_4
private theorem n3516_0_0j10 : SpanFeatureComponent (atomOwner ⟨3516,by decide⟩) 125 (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) (⟨5277897,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3516_valid endpointValue3517_valid endpointPass3516_10
theorem atomReplay3516 : Numerics.SpanFeatureBounds (atomOwner ⟨3516,by decide⟩) (atomSpan ⟨3516,by decide⟩) (atomLeft ⟨3516,by decide⟩) (atomRight ⟨3516,by decide⟩) := by
  have hs : atomSpan ⟨3516,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3516,by decide⟩ = (⟨28500304663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3516,by decide⟩ = (⟨5277897,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3516_0_0j0
  · exact n3516_0_0j1
  · exact n3516_0_0j2
  · exact n3516_0_0j3
  · exact n3516_0_0j4
  · exact n3516_0_0j5
  · exact n3516_0_0j6
  · exact n3516_0_0j7
  · exact n3516_0_0j8
  · exact n3516_0_0j9
  · exact n3516_0_0j10
private theorem n3517_0_0j0 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t0
private theorem n3517_0_0j1 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t1
private theorem n3517_0_0j2 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t2
private theorem n3517_0_0j3 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t3
private theorem n3517_0_0j5 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t5
private theorem n3517_0_0j6 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3517_0_0v (fun _ => activeSpan125) n3517_0_0t6
private theorem n3517_0_0j7 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t7
private theorem n3517_0_0j8 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t8
private theorem n3517_0_0j9 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3517_0_0v (by simp) n3517_0_0t9
private theorem n3517_0_0j4 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3517_valid endpointValue3518_valid endpointPass3517_4
private theorem n3517_0_0j10 : SpanFeatureComponent (atomOwner ⟨3517,by decide⟩) 125 (⟨5277897,8388608,by decide,by decide⟩ : ℚ) (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3517_valid endpointValue3518_valid endpointPass3517_10
theorem atomReplay3517 : Numerics.SpanFeatureBounds (atomOwner ⟨3517,by decide⟩) (atomSpan ⟨3517,by decide⟩) (atomLeft ⟨3517,by decide⟩) (atomRight ⟨3517,by decide⟩) := by
  have hs : atomSpan ⟨3517,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3517,by decide⟩ = (⟨5277897,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3517,by decide⟩ = (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3517_0_0j0
  · exact n3517_0_0j1
  · exact n3517_0_0j2
  · exact n3517_0_0j3
  · exact n3517_0_0j4
  · exact n3517_0_0j5
  · exact n3517_0_0j6
  · exact n3517_0_0j7
  · exact n3517_0_0j8
  · exact n3517_0_0j9
  · exact n3517_0_0j10
private theorem n3518_0_0j0 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t0
private theorem n3518_0_0j1 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t1
private theorem n3518_0_0j2 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t2
private theorem n3518_0_0j3 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t3
private theorem n3518_0_0j5 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t5
private theorem n3518_0_0j6 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3518_0_0v (fun _ => activeSpan125) n3518_0_0t6
private theorem n3518_0_0j7 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t7
private theorem n3518_0_0j8 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t8
private theorem n3518_0_0j9 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3518_0_0v (by simp) n3518_0_0t9
private theorem n3518_0_0j4 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3518_valid endpointValue3519_valid endpointPass3518_4
private theorem n3518_0_0j10 : SpanFeatureComponent (atomOwner ⟨3518,by decide⟩) 125 (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) (⟨89066621,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3518_valid endpointValue3519_valid endpointPass3518_10
theorem atomReplay3518 : Numerics.SpanFeatureBounds (atomOwner ⟨3518,by decide⟩) (atomSpan ⟨3518,by decide⟩) (atomLeft ⟨3518,by decide⟩) (atomRight ⟨3518,by decide⟩) := by
  have hs : atomSpan ⟨3518,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3518,by decide⟩ = (⟨28500981821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3518,by decide⟩ = (⟨89066621,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3518_0_0j0
  · exact n3518_0_0j1
  · exact n3518_0_0j2
  · exact n3518_0_0j3
  · exact n3518_0_0j4
  · exact n3518_0_0j5
  · exact n3518_0_0j6
  · exact n3518_0_0j7
  · exact n3518_0_0j8
  · exact n3518_0_0j9
  · exact n3518_0_0j10
private theorem n3519_0_0j0 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t0
private theorem n3519_0_0j1 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t1
private theorem n3519_0_0j2 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t2
private theorem n3519_0_0j3 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t3
private theorem n3519_0_0j5 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t5
private theorem n3519_0_0j6 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3519_0_0v (fun _ => activeSpan125) n3519_0_0t6
private theorem n3519_0_0j7 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t7
private theorem n3519_0_0j8 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t8
private theorem n3519_0_0j9 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3519_0_0v (by simp) n3519_0_0t9
private theorem n3519_0_0j4 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3519_valid endpointValue3520_valid endpointPass3519_4
private theorem n3519_0_0j10 : SpanFeatureComponent (atomOwner ⟨3519,by decide⟩) 125 (⟨89066621,141557760,by decide,by decide⟩ : ℚ) (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3519_valid endpointValue3520_valid endpointPass3519_10
theorem atomReplay3519 : Numerics.SpanFeatureBounds (atomOwner ⟨3519,by decide⟩) (atomSpan ⟨3519,by decide⟩) (atomLeft ⟨3519,by decide⟩) (atomRight ⟨3519,by decide⟩) := by
  have hs : atomSpan ⟨3519,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3519,by decide⟩ = (⟨89066621,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3519,by decide⟩ = (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3519_0_0j0
  · exact n3519_0_0j1
  · exact n3519_0_0j2
  · exact n3519_0_0j3
  · exact n3519_0_0j4
  · exact n3519_0_0j5
  · exact n3519_0_0j6
  · exact n3519_0_0j7
  · exact n3519_0_0j8
  · exact n3519_0_0j9
  · exact n3519_0_0j10

theorem replayPart109 : CoversIndices AtomReplayed 3488 3520 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3488 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3488
  · intro h
    exact atomReplay3489
  · intro h
    exact atomReplay3490
  · intro h
    exact atomReplay3491
  · intro h
    exact atomReplay3492
  · intro h
    exact atomReplay3493
  · intro h
    exact atomReplay3494
  · intro h
    exact atomReplay3495
  · intro h
    exact atomReplay3496
  · intro h
    exact atomReplay3497
  · intro h
    exact atomReplay3498
  · intro h
    exact atomReplay3499
  · intro h
    exact atomReplay3500
  · intro h
    exact atomReplay3501
  · intro h
    exact atomReplay3502
  · intro h
    exact atomReplay3503
  · intro h
    exact atomReplay3504
  · intro h
    exact atomReplay3505
  · intro h
    exact atomReplay3506
  · intro h
    exact atomReplay3507
  · intro h
    exact atomReplay3508
  · intro h
    exact atomReplay3509
  · intro h
    exact atomReplay3510
  · intro h
    exact atomReplay3511
  · intro h
    exact atomReplay3512
  · intro h
    exact atomReplay3513
  · intro h
    exact atomReplay3514
  · intro h
    exact atomReplay3515
  · intro h
    exact atomReplay3516
  · intro h
    exact atomReplay3517
  · intro h
    exact atomReplay3518
  · intro h
    exact atomReplay3519
end Frankl.CertificateFeature
