import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part257
import Frankl.CertificateFeatureReplay.Part255
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8224_0_0j0 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t0
private theorem n8224_0_0j1 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t1
private theorem n8224_0_0j2 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t2
private theorem n8224_0_0j3 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t3
private theorem n8224_0_0j5 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t5
private theorem n8224_0_0j6 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8224_0_0v (fun _ => activeSpan133) n8224_0_0t6
private theorem n8224_0_0j7 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t7
private theorem n8224_0_0j8 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t8
private theorem n8224_0_0j9 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8224_0_0v (by simp) n8224_0_0t9
private theorem n8224_0_0j4 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8224_valid endpointValue8225_valid endpointPass8224_4
private theorem n8224_0_0j10 : SpanFeatureComponent (atomOwner ⟨8224,by decide⟩) 133 (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8224_valid endpointValue8225_valid endpointPass8224_10
theorem atomReplay8224 : Numerics.SpanFeatureBounds (atomOwner ⟨8224,by decide⟩) (atomSpan ⟨8224,by decide⟩) (atomLeft ⟨8224,by decide⟩) (atomRight ⟨8224,by decide⟩) := by
  have hs : atomSpan ⟨8224,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8224,by decide⟩ = (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8224,by decide⟩ = (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8224_0_0j0
  · exact n8224_0_0j1
  · exact n8224_0_0j2
  · exact n8224_0_0j3
  · exact n8224_0_0j4
  · exact n8224_0_0j5
  · exact n8224_0_0j6
  · exact n8224_0_0j7
  · exact n8224_0_0j8
  · exact n8224_0_0j9
  · exact n8224_0_0j10
private theorem n8225_0_0j0 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t0
private theorem n8225_0_0j1 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t1
private theorem n8225_0_0j2 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t2
private theorem n8225_0_0j3 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t3
private theorem n8225_0_0j5 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t5
private theorem n8225_0_0j6 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8225_0_0v (fun _ => activeSpan133) n8225_0_0t6
private theorem n8225_0_0j7 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t7
private theorem n8225_0_0j8 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t8
private theorem n8225_0_0j9 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8225_0_0v (by simp) n8225_0_0t9
private theorem n8225_0_0j4 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8225_valid endpointValue8226_valid endpointPass8225_4
private theorem n8225_0_0j10 : SpanFeatureComponent (atomOwner ⟨8225,by decide⟩) 133 (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8225_valid endpointValue8226_valid endpointPass8225_10
theorem atomReplay8225 : Numerics.SpanFeatureBounds (atomOwner ⟨8225,by decide⟩) (atomSpan ⟨8225,by decide⟩) (atomLeft ⟨8225,by decide⟩) (atomRight ⟨8225,by decide⟩) := by
  have hs : atomSpan ⟨8225,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8225,by decide⟩ = (⟨3778156693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8225,by decide⟩ = (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8225_0_0j0
  · exact n8225_0_0j1
  · exact n8225_0_0j2
  · exact n8225_0_0j3
  · exact n8225_0_0j4
  · exact n8225_0_0j5
  · exact n8225_0_0j6
  · exact n8225_0_0j7
  · exact n8225_0_0j8
  · exact n8225_0_0j9
  · exact n8225_0_0j10
private theorem n8226_0_0j0 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t0
private theorem n8226_0_0j1 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t1
private theorem n8226_0_0j2 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t2
private theorem n8226_0_0j3 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t3
private theorem n8226_0_0j5 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t5
private theorem n8226_0_0j6 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8226_0_0v (fun _ => activeSpan133) n8226_0_0t6
private theorem n8226_0_0j7 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t7
private theorem n8226_0_0j8 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t8
private theorem n8226_0_0j9 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8226_0_0v (by simp) n8226_0_0t9
private theorem n8226_0_0j4 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8226_valid endpointValue8227_valid endpointPass8226_4
private theorem n8226_0_0j10 : SpanFeatureComponent (atomOwner ⟨8226,by decide⟩) 133 (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) (⟨2186497,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8226_valid endpointValue8227_valid endpointPass8226_10
theorem atomReplay8226 : Numerics.SpanFeatureBounds (atomOwner ⟨8226,by decide⟩) (atomSpan ⟨8226,by decide⟩) (atomLeft ⟨8226,by decide⟩) (atomRight ⟨8226,by decide⟩) := by
  have hs : atomSpan ⟨8226,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8226,by decide⟩ = (⟨30225693961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8226,by decide⟩ = (⟨2186497,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8226_0_0j0
  · exact n8226_0_0j1
  · exact n8226_0_0j2
  · exact n8226_0_0j3
  · exact n8226_0_0j4
  · exact n8226_0_0j5
  · exact n8226_0_0j6
  · exact n8226_0_0j7
  · exact n8226_0_0j8
  · exact n8226_0_0j9
  · exact n8226_0_0j10
private theorem n8227_0_0j0 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t0
private theorem n8227_0_0j1 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t1
private theorem n8227_0_0j2 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t2
private theorem n8227_0_0j3 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t3
private theorem n8227_0_0j5 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t5
private theorem n8227_0_0j6 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8227_0_0v (fun _ => activeSpan133) n8227_0_0t6
private theorem n8227_0_0j7 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t7
private theorem n8227_0_0j8 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t8
private theorem n8227_0_0j9 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8227_0_0v (by simp) n8227_0_0t9
private theorem n8227_0_0j4 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8227_valid endpointValue8228_valid endpointPass8227_4
private theorem n8227_0_0j10 : SpanFeatureComponent (atomOwner ⟨8227,by decide⟩) 133 (⟨2186497,3276800,by decide,by decide⟩ : ℚ) (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8227_valid endpointValue8228_valid endpointPass8227_10
theorem atomReplay8227 : Numerics.SpanFeatureBounds (atomOwner ⟨8227,by decide⟩) (atomSpan ⟨8227,by decide⟩) (atomLeft ⟨8227,by decide⟩) (atomRight ⟨8227,by decide⟩) := by
  have hs : atomSpan ⟨8227,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8227,by decide⟩ = (⟨2186497,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8227,by decide⟩ = (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8227_0_0j0
  · exact n8227_0_0j1
  · exact n8227_0_0j2
  · exact n8227_0_0j3
  · exact n8227_0_0j4
  · exact n8227_0_0j5
  · exact n8227_0_0j6
  · exact n8227_0_0j7
  · exact n8227_0_0j8
  · exact n8227_0_0j9
  · exact n8227_0_0j10
private theorem n8228_0_0j0 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t0
private theorem n8228_0_0j1 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t1
private theorem n8228_0_0j2 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t2
private theorem n8228_0_0j3 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t3
private theorem n8228_0_0j5 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t5
private theorem n8228_0_0j6 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8228_0_0v (fun _ => activeSpan133) n8228_0_0t6
private theorem n8228_0_0j7 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t7
private theorem n8228_0_0j8 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t8
private theorem n8228_0_0j9 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8228_0_0v (by simp) n8228_0_0t9
private theorem n8228_0_0j4 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8228_valid endpointValue8229_valid endpointPass8228_4
private theorem n8228_0_0j10 : SpanFeatureComponent (atomOwner ⟨8228,by decide⟩) 133 (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8228_valid endpointValue8229_valid endpointPass8228_10
theorem atomReplay8228 : Numerics.SpanFeatureBounds (atomOwner ⟨8228,by decide⟩) (atomSpan ⟨8228,by decide⟩) (atomLeft ⟨8228,by decide⟩) (atomRight ⟨8228,by decide⟩) := by
  have hs : atomSpan ⟨8228,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8228,by decide⟩ = (⟨30226575239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8228,by decide⟩ = (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8228_0_0j0
  · exact n8228_0_0j1
  · exact n8228_0_0j2
  · exact n8228_0_0j3
  · exact n8228_0_0j4
  · exact n8228_0_0j5
  · exact n8228_0_0j6
  · exact n8228_0_0j7
  · exact n8228_0_0j8
  · exact n8228_0_0j9
  · exact n8228_0_0j10
private theorem n8229_0_0j0 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t0
private theorem n8229_0_0j1 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t1
private theorem n8229_0_0j2 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t2
private theorem n8229_0_0j3 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t3
private theorem n8229_0_0j5 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t5
private theorem n8229_0_0j6 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8229_0_0v (fun _ => activeSpan133) n8229_0_0t6
private theorem n8229_0_0j7 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t7
private theorem n8229_0_0j8 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t8
private theorem n8229_0_0j9 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8229_0_0v (by simp) n8229_0_0t9
private theorem n8229_0_0j4 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8229_valid endpointValue8230_valid endpointPass8229_4
private theorem n8229_0_0j10 : SpanFeatureComponent (atomOwner ⟨8229,by decide⟩) 133 (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8229_valid endpointValue8230_valid endpointPass8229_10
theorem atomReplay8229 : Numerics.SpanFeatureBounds (atomOwner ⟨8229,by decide⟩) (atomSpan ⟨8229,by decide⟩) (atomLeft ⟨8229,by decide⟩) (atomRight ⟨8229,by decide⟩) := by
  have hs : atomSpan ⟨8229,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8229,by decide⟩ = (⟨3778377011,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8229,by decide⟩ = (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8229_0_0j0
  · exact n8229_0_0j1
  · exact n8229_0_0j2
  · exact n8229_0_0j3
  · exact n8229_0_0j4
  · exact n8229_0_0j5
  · exact n8229_0_0j6
  · exact n8229_0_0j7
  · exact n8229_0_0j8
  · exact n8229_0_0j9
  · exact n8229_0_0j10
private theorem n8230_0_0j0 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t0
private theorem n8230_0_0j1 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t1
private theorem n8230_0_0j2 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t2
private theorem n8230_0_0j3 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t3
private theorem n8230_0_0j5 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t5
private theorem n8230_0_0j6 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8230_0_0v (fun _ => activeSpan133) n8230_0_0t6
private theorem n8230_0_0j7 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t7
private theorem n8230_0_0j8 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t8
private theorem n8230_0_0j9 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8230_0_0v (by simp) n8230_0_0t9
private theorem n8230_0_0j4 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8230_valid endpointValue8231_valid endpointPass8230_4
private theorem n8230_0_0j10 : SpanFeatureComponent (atomOwner ⟨8230,by decide⟩) 133 (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) (⟨472310909,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8230_valid endpointValue8231_valid endpointPass8230_10
theorem atomReplay8230 : Numerics.SpanFeatureBounds (atomOwner ⟨8230,by decide⟩) (atomSpan ⟨8230,by decide⟩) (atomLeft ⟨8230,by decide⟩) (atomRight ⟨8230,by decide⟩) := by
  have hs : atomSpan ⟨8230,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8230,by decide⟩ = (⟨1119535447,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8230,by decide⟩ = (⟨472310909,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8230_0_0j0
  · exact n8230_0_0j1
  · exact n8230_0_0j2
  · exact n8230_0_0j3
  · exact n8230_0_0j4
  · exact n8230_0_0j5
  · exact n8230_0_0j6
  · exact n8230_0_0j7
  · exact n8230_0_0j8
  · exact n8230_0_0j9
  · exact n8230_0_0j10
private theorem n8231_0_0j0 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t0
private theorem n8231_0_0j1 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t1
private theorem n8231_0_0j2 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t2
private theorem n8231_0_0j3 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t3
private theorem n8231_0_0j5 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t5
private theorem n8231_0_0j6 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8231_0_0v (fun _ => activeSpan133) n8231_0_0t6
private theorem n8231_0_0j7 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t7
private theorem n8231_0_0j8 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t8
private theorem n8231_0_0j9 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8231_0_0v (by simp) n8231_0_0t9
private theorem n8231_0_0j4 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8231_valid endpointValue8232_valid endpointPass8231_4
private theorem n8231_0_0j10 : SpanFeatureComponent (atomOwner ⟨8231,by decide⟩) 133 (⟨472310909,707788800,by decide,by decide⟩ : ℚ) (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8231_valid endpointValue8232_valid endpointPass8231_10
theorem atomReplay8231 : Numerics.SpanFeatureBounds (atomOwner ⟨8231,by decide⟩) (atomSpan ⟨8231,by decide⟩) (atomLeft ⟨8231,by decide⟩) (atomRight ⟨8231,by decide⟩) := by
  have hs : atomSpan ⟨8231,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8231,by decide⟩ = (⟨472310909,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8231,by decide⟩ = (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8231_0_0j0
  · exact n8231_0_0j1
  · exact n8231_0_0j2
  · exact n8231_0_0j3
  · exact n8231_0_0j4
  · exact n8231_0_0j5
  · exact n8231_0_0j6
  · exact n8231_0_0j7
  · exact n8231_0_0j8
  · exact n8231_0_0j9
  · exact n8231_0_0j10
private theorem n8232_0_0j0 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t0
private theorem n8232_0_0j1 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t1
private theorem n8232_0_0j2 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t2
private theorem n8232_0_0j3 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t3
private theorem n8232_0_0j5 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t5
private theorem n8232_0_0j6 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8232_0_0v (fun _ => activeSpan133) n8232_0_0t6
private theorem n8232_0_0j7 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t7
private theorem n8232_0_0j8 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t8
private theorem n8232_0_0j9 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8232_0_0v (by simp) n8232_0_0t9
private theorem n8232_0_0j4 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8232_valid endpointValue8233_valid endpointPass8232_4
private theorem n8232_0_0j10 : SpanFeatureComponent (atomOwner ⟨8232,by decide⟩) 133 (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) (⟨139948059,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8232_valid endpointValue8233_valid endpointPass8232_10
theorem atomReplay8232 : Numerics.SpanFeatureBounds (atomOwner ⟨8232,by decide⟩) (atomSpan ⟨8232,by decide⟩) (atomLeft ⟨8232,by decide⟩) (atomRight ⟨8232,by decide⟩) := by
  have hs : atomSpan ⟨8232,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8232,by decide⟩ = (⟨30228339403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8232,by decide⟩ = (⟨139948059,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8232_0_0j0
  · exact n8232_0_0j1
  · exact n8232_0_0j2
  · exact n8232_0_0j3
  · exact n8232_0_0j4
  · exact n8232_0_0j5
  · exact n8232_0_0j6
  · exact n8232_0_0j7
  · exact n8232_0_0j8
  · exact n8232_0_0j9
  · exact n8232_0_0j10
private theorem n8233_0_0j0 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t0
private theorem n8233_0_0j1 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t1
private theorem n8233_0_0j2 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t2
private theorem n8233_0_0j3 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t3
private theorem n8233_0_0j5 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t5
private theorem n8233_0_0j6 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8233_0_0v (fun _ => activeSpan133) n8233_0_0t6
private theorem n8233_0_0j7 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t7
private theorem n8233_0_0j8 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t8
private theorem n8233_0_0j9 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8233_0_0v (by simp) n8233_0_0t9
private theorem n8233_0_0j4 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8233_valid endpointValue8234_valid endpointPass8233_4
private theorem n8233_0_0j10 : SpanFeatureComponent (atomOwner ⟨8233,by decide⟩) 133 (⟨139948059,209715200,by decide,by decide⟩ : ℚ) (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8233_valid endpointValue8234_valid endpointPass8233_10
theorem atomReplay8233 : Numerics.SpanFeatureBounds (atomOwner ⟨8233,by decide⟩) (atomSpan ⟨8233,by decide⟩) (atomLeft ⟨8233,by decide⟩) (atomRight ⟨8233,by decide⟩) := by
  have hs : atomSpan ⟨8233,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8233,by decide⟩ = (⟨139948059,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8233,by decide⟩ = (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8233_0_0j0
  · exact n8233_0_0j1
  · exact n8233_0_0j2
  · exact n8233_0_0j3
  · exact n8233_0_0j4
  · exact n8233_0_0j5
  · exact n8233_0_0j6
  · exact n8233_0_0j7
  · exact n8233_0_0j8
  · exact n8233_0_0j9
  · exact n8233_0_0j10
private theorem n8234_0_0j0 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t0
private theorem n8234_0_0j1 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t1
private theorem n8234_0_0j2 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t2
private theorem n8234_0_0j3 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t3
private theorem n8234_0_0j5 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t5
private theorem n8234_0_0j6 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8234_0_0v (fun _ => activeSpan133) n8234_0_0t6
private theorem n8234_0_0j7 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t7
private theorem n8234_0_0j8 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t8
private theorem n8234_0_0j9 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8234_0_0v (by simp) n8234_0_0t9
private theorem n8234_0_0j4 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8234_valid endpointValue8235_valid endpointPass8234_4
private theorem n8234_0_0j10 : SpanFeatureComponent (atomOwner ⟨8234,by decide⟩) 133 (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) (⟨7380289,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8234_valid endpointValue8235_valid endpointPass8234_10
theorem atomReplay8234 : Numerics.SpanFeatureBounds (atomOwner ⟨8234,by decide⟩) (atomSpan ⟨8234,by decide⟩) (atomLeft ⟨8234,by decide⟩) (atomRight ⟨8234,by decide⟩) := by
  have hs : atomSpan ⟨8234,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8234,by decide⟩ = (⟨30229222193,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8234,by decide⟩ = (⟨7380289,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8234_0_0j0
  · exact n8234_0_0j1
  · exact n8234_0_0j2
  · exact n8234_0_0j3
  · exact n8234_0_0j4
  · exact n8234_0_0j5
  · exact n8234_0_0j6
  · exact n8234_0_0j7
  · exact n8234_0_0j8
  · exact n8234_0_0j9
  · exact n8234_0_0j10
private theorem n8235_0_0j0 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t0
private theorem n8235_0_0j1 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t1
private theorem n8235_0_0j2 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t2
private theorem n8235_0_0j3 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t3
private theorem n8235_0_0j5 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t5
private theorem n8235_0_0j6 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8235_0_0v (fun _ => activeSpan133) n8235_0_0t6
private theorem n8235_0_0j7 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t7
private theorem n8235_0_0j8 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t8
private theorem n8235_0_0j9 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8235_0_0v (by simp) n8235_0_0t9
private theorem n8235_0_0j4 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8235_valid endpointValue8236_valid endpointPass8235_4
private theorem n8235_0_0j10 : SpanFeatureComponent (atomOwner ⟨8235,by decide⟩) 133 (⟨7380289,11059200,by decide,by decide⟩ : ℚ) (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8235_valid endpointValue8236_valid endpointPass8235_10
theorem atomReplay8235 : Numerics.SpanFeatureBounds (atomOwner ⟨8235,by decide⟩) (atomSpan ⟨8235,by decide⟩) (atomLeft ⟨8235,by decide⟩) (atomRight ⟨8235,by decide⟩) := by
  have hs : atomSpan ⟨8235,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8235,by decide⟩ = (⟨7380289,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8235,by decide⟩ = (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8235_0_0j0
  · exact n8235_0_0j1
  · exact n8235_0_0j2
  · exact n8235_0_0j3
  · exact n8235_0_0j4
  · exact n8235_0_0j5
  · exact n8235_0_0j6
  · exact n8235_0_0j7
  · exact n8235_0_0j8
  · exact n8235_0_0j9
  · exact n8235_0_0j10
private theorem n8236_0_0j0 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t0
private theorem n8236_0_0j1 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t1
private theorem n8236_0_0j2 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t2
private theorem n8236_0_0j3 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t3
private theorem n8236_0_0j5 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t5
private theorem n8236_0_0j6 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8236_0_0v (fun _ => activeSpan133) n8236_0_0t6
private theorem n8236_0_0j7 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t7
private theorem n8236_0_0j8 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t8
private theorem n8236_0_0j9 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8236_0_0v (by simp) n8236_0_0t9
private theorem n8236_0_0j4 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8236_valid endpointValue8237_valid endpointPass8236_4
private theorem n8236_0_0j10 : SpanFeatureComponent (atomOwner ⟨8236,by decide⟩) 133 (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8236_valid endpointValue8237_valid endpointPass8236_10
theorem atomReplay8236 : Numerics.SpanFeatureBounds (atomOwner ⟨8236,by decide⟩) (atomSpan ⟨8236,by decide⟩) (atomLeft ⟨8236,by decide⟩) (atomRight ⟨8236,by decide⟩) := by
  have hs : atomSpan ⟨8236,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8236,by decide⟩ = (⟨1119633533,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8236,by decide⟩ = (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8236_0_0j0
  · exact n8236_0_0j1
  · exact n8236_0_0j2
  · exact n8236_0_0j3
  · exact n8236_0_0j4
  · exact n8236_0_0j5
  · exact n8236_0_0j6
  · exact n8236_0_0j7
  · exact n8236_0_0j8
  · exact n8236_0_0j9
  · exact n8236_0_0j10
private theorem n8237_0_0j0 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t0
private theorem n8237_0_0j1 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t1
private theorem n8237_0_0j2 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t2
private theorem n8237_0_0j3 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t3
private theorem n8237_0_0j5 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t5
private theorem n8237_0_0j6 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8237_0_0v (fun _ => activeSpan133) n8237_0_0t6
private theorem n8237_0_0j7 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t7
private theorem n8237_0_0j8 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t8
private theorem n8237_0_0j9 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8237_0_0v (by simp) n8237_0_0t9
private theorem n8237_0_0j4 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8237_valid endpointValue8238_valid endpointPass8237_4
private theorem n8237_0_0j10 : SpanFeatureComponent (atomOwner ⟨8237,by decide⟩) 133 (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8237_valid endpointValue8238_valid endpointPass8237_10
theorem atomReplay8237 : Numerics.SpanFeatureBounds (atomOwner ⟨8237,by decide⟩) (atomSpan ⟨8237,by decide⟩) (atomLeft ⟨8237,by decide⟩) (atomRight ⟨8237,by decide⟩) := by
  have hs : atomSpan ⟨8237,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8237,by decide⟩ = (⟨3778818391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8237,by decide⟩ = (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8237_0_0j0
  · exact n8237_0_0j1
  · exact n8237_0_0j2
  · exact n8237_0_0j3
  · exact n8237_0_0j4
  · exact n8237_0_0j5
  · exact n8237_0_0j6
  · exact n8237_0_0j7
  · exact n8237_0_0j8
  · exact n8237_0_0j9
  · exact n8237_0_0j10
private theorem n8238_0_0j0 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t0
private theorem n8238_0_0j1 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t1
private theorem n8238_0_0j2 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t2
private theorem n8238_0_0j3 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t3
private theorem n8238_0_0j5 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t5
private theorem n8238_0_0j6 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8238_0_0v (fun _ => activeSpan133) n8238_0_0t6
private theorem n8238_0_0j7 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t7
private theorem n8238_0_0j8 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t8
private theorem n8238_0_0j9 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8238_0_0v (by simp) n8238_0_0t9
private theorem n8238_0_0j4 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8238_valid endpointValue8239_valid endpointPass8238_4
private theorem n8238_0_0j10 : SpanFeatureComponent (atomOwner ⟨8238,by decide⟩) 133 (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) (⟨17495041,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8238_valid endpointValue8239_valid endpointPass8238_10
theorem atomReplay8238 : Numerics.SpanFeatureBounds (atomOwner ⟨8238,by decide⟩) (atomSpan ⟨8238,by decide⟩) (atomLeft ⟨8238,by decide⟩) (atomRight ⟨8238,by decide⟩) := by
  have hs : atomSpan ⟨8238,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8238,by decide⟩ = (⟨30230988949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8238,by decide⟩ = (⟨17495041,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8238_0_0j0
  · exact n8238_0_0j1
  · exact n8238_0_0j2
  · exact n8238_0_0j3
  · exact n8238_0_0j4
  · exact n8238_0_0j5
  · exact n8238_0_0j6
  · exact n8238_0_0j7
  · exact n8238_0_0j8
  · exact n8238_0_0j9
  · exact n8238_0_0j10
private theorem n8239_0_0j0 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t0
private theorem n8239_0_0j1 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t1
private theorem n8239_0_0j2 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t2
private theorem n8239_0_0j3 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t3
private theorem n8239_0_0j5 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t5
private theorem n8239_0_0j6 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8239_0_0v (fun _ => activeSpan133) n8239_0_0t6
private theorem n8239_0_0j7 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t7
private theorem n8239_0_0j8 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t8
private theorem n8239_0_0j9 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8239_0_0v (by simp) n8239_0_0t9
private theorem n8239_0_0j4 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8239_valid endpointValue8240_valid endpointPass8239_4
private theorem n8239_0_0j10 : SpanFeatureComponent (atomOwner ⟨8239,by decide⟩) 133 (⟨17495041,26214400,by decide,by decide⟩ : ℚ) (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8239_valid endpointValue8240_valid endpointPass8239_10
theorem atomReplay8239 : Numerics.SpanFeatureBounds (atomOwner ⟨8239,by decide⟩) (atomSpan ⟨8239,by decide⟩) (atomLeft ⟨8239,by decide⟩) (atomRight ⟨8239,by decide⟩) := by
  have hs : atomSpan ⟨8239,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8239,by decide⟩ = (⟨17495041,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8239,by decide⟩ = (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8239_0_0j0
  · exact n8239_0_0j1
  · exact n8239_0_0j2
  · exact n8239_0_0j3
  · exact n8239_0_0j4
  · exact n8239_0_0j5
  · exact n8239_0_0j6
  · exact n8239_0_0j7
  · exact n8239_0_0j8
  · exact n8239_0_0j9
  · exact n8239_0_0j10
private theorem n8240_0_0j0 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t0
private theorem n8240_0_0j1 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t1
private theorem n8240_0_0j2 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t2
private theorem n8240_0_0j3 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t3
private theorem n8240_0_0j5 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t5
private theorem n8240_0_0j6 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8240_0_0v (fun _ => activeSpan133) n8240_0_0t6
private theorem n8240_0_0j7 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t7
private theorem n8240_0_0j8 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t8
private theorem n8240_0_0j9 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8240_0_0v (by simp) n8240_0_0t9
private theorem n8240_0_0j4 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8240_valid endpointValue8241_valid endpointPass8240_4
private theorem n8240_0_0j10 : SpanFeatureComponent (atomOwner ⟨8240,by decide⟩) 133 (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8240_valid endpointValue8241_valid endpointPass8240_10
theorem atomReplay8240 : Numerics.SpanFeatureBounds (atomOwner ⟨8240,by decide⟩) (atomSpan ⟨8240,by decide⟩) (atomLeft ⟨8240,by decide⟩) (atomRight ⟨8240,by decide⟩) := by
  have hs : atomSpan ⟨8240,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8240,by decide⟩ = (⟨30231872819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8240,by decide⟩ = (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8240_0_0j0
  · exact n8240_0_0j1
  · exact n8240_0_0j2
  · exact n8240_0_0j3
  · exact n8240_0_0j4
  · exact n8240_0_0j5
  · exact n8240_0_0j6
  · exact n8240_0_0j7
  · exact n8240_0_0j8
  · exact n8240_0_0j9
  · exact n8240_0_0j10
private theorem n8241_0_0j0 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t0
private theorem n8241_0_0j1 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t1
private theorem n8241_0_0j2 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t2
private theorem n8241_0_0j3 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t3
private theorem n8241_0_0j5 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t5
private theorem n8241_0_0j6 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8241_0_0v (fun _ => activeSpan133) n8241_0_0t6
private theorem n8241_0_0j7 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t7
private theorem n8241_0_0j8 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t8
private theorem n8241_0_0j9 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8241_0_0v (by simp) n8241_0_0t9
private theorem n8241_0_0j4 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8241_valid endpointValue8242_valid endpointPass8241_4
private theorem n8241_0_0j10 : SpanFeatureComponent (atomOwner ⟨8241,by decide⟩) 133 (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8241_valid endpointValue8242_valid endpointPass8241_10
theorem atomReplay8241 : Numerics.SpanFeatureBounds (atomOwner ⟨8241,by decide⟩) (atomSpan ⟨8241,by decide⟩) (atomLeft ⟨8241,by decide⟩) (atomRight ⟨8241,by decide⟩) := by
  have hs : atomSpan ⟨8241,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8241,by decide⟩ = (⟨3779039357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8241,by decide⟩ = (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8241_0_0j0
  · exact n8241_0_0j1
  · exact n8241_0_0j2
  · exact n8241_0_0j3
  · exact n8241_0_0j4
  · exact n8241_0_0j5
  · exact n8241_0_0j6
  · exact n8241_0_0j7
  · exact n8241_0_0j8
  · exact n8241_0_0j9
  · exact n8241_0_0j10
private theorem n8242_0_0j0 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t0
private theorem n8242_0_0j1 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t1
private theorem n8242_0_0j2 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t2
private theorem n8242_0_0j3 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t3
private theorem n8242_0_0j5 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t5
private theorem n8242_0_0j6 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8242_0_0v (fun _ => activeSpan133) n8242_0_0t6
private theorem n8242_0_0j7 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t7
private theorem n8242_0_0j8 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t8
private theorem n8242_0_0j9 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8242_0_0v (by simp) n8242_0_0t9
private theorem n8242_0_0j4 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8242_valid endpointValue8243_valid endpointPass8242_4
private theorem n8242_0_0j10 : SpanFeatureComponent (atomOwner ⟨8242,by decide⟩) 133 (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) (⟨59049217,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8242_valid endpointValue8243_valid endpointPass8242_10
theorem atomReplay8242 : Numerics.SpanFeatureBounds (atomOwner ⟨8242,by decide⟩) (atomSpan ⟨8242,by decide⟩) (atomLeft ⟨8242,by decide⟩) (atomRight ⟨8242,by decide⟩) := by
  have hs : atomSpan ⟨8242,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8242,by decide⟩ = (⟨1119731739,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8242,by decide⟩ = (⟨59049217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8242_0_0j0
  · exact n8242_0_0j1
  · exact n8242_0_0j2
  · exact n8242_0_0j3
  · exact n8242_0_0j4
  · exact n8242_0_0j5
  · exact n8242_0_0j6
  · exact n8242_0_0j7
  · exact n8242_0_0j8
  · exact n8242_0_0j9
  · exact n8242_0_0j10
private theorem n8243_0_0j0 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t0
private theorem n8243_0_0j1 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t1
private theorem n8243_0_0j2 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t2
private theorem n8243_0_0j3 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t3
private theorem n8243_0_0j5 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t5
private theorem n8243_0_0j6 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8243_0_0v (fun _ => activeSpan133) n8243_0_0t6
private theorem n8243_0_0j7 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t7
private theorem n8243_0_0j8 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t8
private theorem n8243_0_0j9 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8243_0_0v (by simp) n8243_0_0t9
private theorem n8243_0_0j4 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8243_valid endpointValue8244_valid endpointPass8243_4
private theorem n8243_0_0j10 : SpanFeatureComponent (atomOwner ⟨8243,by decide⟩) 133 (⟨59049217,88473600,by decide,by decide⟩ : ℚ) (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8243_valid endpointValue8244_valid endpointPass8243_10
theorem atomReplay8243 : Numerics.SpanFeatureBounds (atomOwner ⟨8243,by decide⟩) (atomSpan ⟨8243,by decide⟩) (atomLeft ⟨8243,by decide⟩) (atomRight ⟨8243,by decide⟩) := by
  have hs : atomSpan ⟨8243,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8243,by decide⟩ = (⟨59049217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8243,by decide⟩ = (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8243_0_0j0
  · exact n8243_0_0j1
  · exact n8243_0_0j2
  · exact n8243_0_0j3
  · exact n8243_0_0j4
  · exact n8243_0_0j5
  · exact n8243_0_0j6
  · exact n8243_0_0j7
  · exact n8243_0_0j8
  · exact n8243_0_0j9
  · exact n8243_0_0j10
private theorem n8244_0_0j0 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t0
private theorem n8244_0_0j1 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t1
private theorem n8244_0_0j2 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t2
private theorem n8244_0_0j3 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t3
private theorem n8244_0_0j5 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t5
private theorem n8244_0_0j6 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8244_0_0v (fun _ => activeSpan133) n8244_0_0t6
private theorem n8244_0_0j7 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t7
private theorem n8244_0_0j8 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t8
private theorem n8244_0_0j9 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8244_0_0v (by simp) n8244_0_0t9
private theorem n8244_0_0j4 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8244_valid endpointValue8245_valid endpointPass8244_4
private theorem n8244_0_0j10 : SpanFeatureComponent (atomOwner ⟨8244,by decide⟩) 133 (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) (⟨139972609,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8244_valid endpointValue8245_valid endpointPass8244_10
theorem atomReplay8244 : Numerics.SpanFeatureBounds (atomOwner ⟨8244,by decide⟩) (atomSpan ⟨8244,by decide⟩) (atomLeft ⟨8244,by decide⟩) (atomRight ⟨8244,by decide⟩) := by
  have hs : atomSpan ⟨8244,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8244,by decide⟩ = (⟨30233641303,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8244,by decide⟩ = (⟨139972609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8244_0_0j0
  · exact n8244_0_0j1
  · exact n8244_0_0j2
  · exact n8244_0_0j3
  · exact n8244_0_0j4
  · exact n8244_0_0j5
  · exact n8244_0_0j6
  · exact n8244_0_0j7
  · exact n8244_0_0j8
  · exact n8244_0_0j9
  · exact n8244_0_0j10
private theorem n8245_0_0j0 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t0
private theorem n8245_0_0j1 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t1
private theorem n8245_0_0j2 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t2
private theorem n8245_0_0j3 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t3
private theorem n8245_0_0j5 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t5
private theorem n8245_0_0j6 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8245_0_0v (fun _ => activeSpan133) n8245_0_0t6
private theorem n8245_0_0j7 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t7
private theorem n8245_0_0j8 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t8
private theorem n8245_0_0j9 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8245_0_0v (by simp) n8245_0_0t9
private theorem n8245_0_0j4 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8245_valid endpointValue8246_valid endpointPass8245_4
private theorem n8245_0_0j10 : SpanFeatureComponent (atomOwner ⟨8245,by decide⟩) 133 (⟨139972609,209715200,by decide,by decide⟩ : ℚ) (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8245_valid endpointValue8246_valid endpointPass8245_10
theorem atomReplay8245 : Numerics.SpanFeatureBounds (atomOwner ⟨8245,by decide⟩) (atomSpan ⟨8245,by decide⟩) (atomLeft ⟨8245,by decide⟩) (atomRight ⟨8245,by decide⟩) := by
  have hs : atomSpan ⟨8245,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8245,by decide⟩ = (⟨139972609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8245,by decide⟩ = (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8245_0_0j0
  · exact n8245_0_0j1
  · exact n8245_0_0j2
  · exact n8245_0_0j3
  · exact n8245_0_0j4
  · exact n8245_0_0j5
  · exact n8245_0_0j6
  · exact n8245_0_0j7
  · exact n8245_0_0j8
  · exact n8245_0_0j9
  · exact n8245_0_0j10
private theorem n8246_0_0j0 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t0
private theorem n8246_0_0j1 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t1
private theorem n8246_0_0j2 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t2
private theorem n8246_0_0j3 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t3
private theorem n8246_0_0j5 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t5
private theorem n8246_0_0j6 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8246_0_0v (fun _ => activeSpan133) n8246_0_0t6
private theorem n8246_0_0j7 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t7
private theorem n8246_0_0j8 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t8
private theorem n8246_0_0j9 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8246_0_0v (by simp) n8246_0_0t9
private theorem n8246_0_0j4 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8246_valid endpointValue8247_valid endpointPass8246_4
private theorem n8246_0_0j10 : SpanFeatureComponent (atomOwner ⟨8246,by decide⟩) 133 (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) (⟨472421377,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8246_valid endpointValue8247_valid endpointPass8246_10
theorem atomReplay8246 : Numerics.SpanFeatureBounds (atomOwner ⟨8246,by decide⟩) (atomSpan ⟨8246,by decide⟩) (atomLeft ⟨8246,by decide⟩) (atomRight ⟨8246,by decide⟩) := by
  have hs : atomSpan ⟨8246,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8246,by decide⟩ = (⟨30234525821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8246,by decide⟩ = (⟨472421377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8246_0_0j0
  · exact n8246_0_0j1
  · exact n8246_0_0j2
  · exact n8246_0_0j3
  · exact n8246_0_0j4
  · exact n8246_0_0j5
  · exact n8246_0_0j6
  · exact n8246_0_0j7
  · exact n8246_0_0j8
  · exact n8246_0_0j9
  · exact n8246_0_0j10
private theorem n8247_0_0j0 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t0
private theorem n8247_0_0j1 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t1
private theorem n8247_0_0j2 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t2
private theorem n8247_0_0j3 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t3
private theorem n8247_0_0j5 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t5
private theorem n8247_0_0j6 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8247_0_0v (fun _ => activeSpan133) n8247_0_0t6
private theorem n8247_0_0j7 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t7
private theorem n8247_0_0j8 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t8
private theorem n8247_0_0j9 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8247_0_0v (by simp) n8247_0_0t9
private theorem n8247_0_0j4 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8247_valid endpointValue8248_valid endpointPass8247_4
private theorem n8247_0_0j10 : SpanFeatureComponent (atomOwner ⟨8247,by decide⟩) 133 (⟨472421377,707788800,by decide,by decide⟩ : ℚ) (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8247_valid endpointValue8248_valid endpointPass8247_10
theorem atomReplay8247 : Numerics.SpanFeatureBounds (atomOwner ⟨8247,by decide⟩) (atomSpan ⟨8247,by decide⟩) (atomLeft ⟨8247,by decide⟩) (atomRight ⟨8247,by decide⟩) := by
  have hs : atomSpan ⟨8247,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8247,by decide⟩ = (⟨472421377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8247,by decide⟩ = (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8247_0_0j0
  · exact n8247_0_0j1
  · exact n8247_0_0j2
  · exact n8247_0_0j3
  · exact n8247_0_0j4
  · exact n8247_0_0j5
  · exact n8247_0_0j6
  · exact n8247_0_0j7
  · exact n8247_0_0j8
  · exact n8247_0_0j9
  · exact n8247_0_0j10
private theorem n8248_0_0j0 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t0
private theorem n8248_0_0j1 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t1
private theorem n8248_0_0j2 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t2
private theorem n8248_0_0j3 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t3
private theorem n8248_0_0j5 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t5
private theorem n8248_0_0j6 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8248_0_0v (fun _ => activeSpan133) n8248_0_0t6
private theorem n8248_0_0j7 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t7
private theorem n8248_0_0j8 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t8
private theorem n8248_0_0j9 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8248_0_0v (by simp) n8248_0_0t9
private theorem n8248_0_0j4 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8248_valid endpointValue8249_valid endpointPass8248_4
private theorem n8248_0_0j10 : SpanFeatureComponent (atomOwner ⟨8248,by decide⟩) 133 (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8248_valid endpointValue8249_valid endpointPass8248_10
theorem atomReplay8248 : Numerics.SpanFeatureBounds (atomOwner ⟨8248,by decide⟩) (atomSpan ⟨8248,by decide⟩) (atomLeft ⟨8248,by decide⟩) (atomRight ⟨8248,by decide⟩) := by
  have hs : atomSpan ⟨8248,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8248,by decide⟩ = (⟨1119830017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8248,by decide⟩ = (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8248_0_0j0
  · exact n8248_0_0j1
  · exact n8248_0_0j2
  · exact n8248_0_0j3
  · exact n8248_0_0j4
  · exact n8248_0_0j5
  · exact n8248_0_0j6
  · exact n8248_0_0j7
  · exact n8248_0_0j8
  · exact n8248_0_0j9
  · exact n8248_0_0j10
private theorem n8249_0_0j0 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t0
private theorem n8249_0_0j1 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t1
private theorem n8249_0_0j2 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t2
private theorem n8249_0_0j3 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t3
private theorem n8249_0_0j5 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t5
private theorem n8249_0_0j6 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8249_0_0v (fun _ => activeSpan133) n8249_0_0t6
private theorem n8249_0_0j7 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t7
private theorem n8249_0_0j8 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t8
private theorem n8249_0_0j9 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8249_0_0v (by simp) n8249_0_0t9
private theorem n8249_0_0j4 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8249_valid endpointValue8250_valid endpointPass8249_4
private theorem n8249_0_0j10 : SpanFeatureComponent (atomOwner ⟨8249,by decide⟩) 133 (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8249_valid endpointValue8250_valid endpointPass8249_10
theorem atomReplay8249 : Numerics.SpanFeatureBounds (atomOwner ⟨8249,by decide⟩) (atomSpan ⟨8249,by decide⟩) (atomLeft ⟨8249,by decide⟩) (atomRight ⟨8249,by decide⟩) := by
  have hs : atomSpan ⟨8249,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8249,by decide⟩ = (⟨3779481601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8249,by decide⟩ = (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8249_0_0j0
  · exact n8249_0_0j1
  · exact n8249_0_0j2
  · exact n8249_0_0j3
  · exact n8249_0_0j4
  · exact n8249_0_0j5
  · exact n8249_0_0j6
  · exact n8249_0_0j7
  · exact n8249_0_0j8
  · exact n8249_0_0j9
  · exact n8249_0_0j10
private theorem n8250_0_0j0 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t0
private theorem n8250_0_0j1 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t1
private theorem n8250_0_0j2 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t2
private theorem n8250_0_0j3 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t3
private theorem n8250_0_0j5 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t5
private theorem n8250_0_0j6 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8250_0_0v (fun _ => activeSpan133) n8250_0_0t6
private theorem n8250_0_0j7 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t7
private theorem n8250_0_0j8 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t8
private theorem n8250_0_0j9 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8250_0_0v (by simp) n8250_0_0t9
private theorem n8250_0_0j4 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8250_valid endpointValue8251_valid endpointPass8250_4
private theorem n8250_0_0j10 : SpanFeatureComponent (atomOwner ⟨8250,by decide⟩) 133 (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) (⟨267,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8250_valid endpointValue8251_valid endpointPass8250_10
theorem atomReplay8250 : Numerics.SpanFeatureBounds (atomOwner ⟨8250,by decide⟩) (atomSpan ⟨8250,by decide⟩) (atomLeft ⟨8250,by decide⟩) (atomRight ⟨8250,by decide⟩) := by
  have hs : atomSpan ⟨8250,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8250,by decide⟩ = (⟨30236295169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8250,by decide⟩ = (⟨267,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8250_0_0j0
  · exact n8250_0_0j1
  · exact n8250_0_0j2
  · exact n8250_0_0j3
  · exact n8250_0_0j4
  · exact n8250_0_0j5
  · exact n8250_0_0j6
  · exact n8250_0_0j7
  · exact n8250_0_0j8
  · exact n8250_0_0j9
  · exact n8250_0_0j10
private theorem n8251_0_0j0 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t0
private theorem n8251_0_0j1 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t1
private theorem n8251_0_0j2 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t2
private theorem n8251_0_0j3 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t3
private theorem n8251_0_0j5 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t5
private theorem n8251_0_0j6 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8251_0_0v (fun _ => activeSpan133) n8251_0_0t6
private theorem n8251_0_0j7 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t7
private theorem n8251_0_0j8 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t8
private theorem n8251_0_0j9 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8251_0_0v (by simp) n8251_0_0t9
private theorem n8251_0_0j4 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8251_valid endpointValue8252_valid endpointPass8251_4
private theorem n8251_0_0j10 : SpanFeatureComponent (atomOwner ⟨8251,by decide⟩) 133 (⟨267,400,by decide,by decide⟩ : ℚ) (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8251_valid endpointValue8252_valid endpointPass8251_10
theorem atomReplay8251 : Numerics.SpanFeatureBounds (atomOwner ⟨8251,by decide⟩) (atomSpan ⟨8251,by decide⟩) (atomLeft ⟨8251,by decide⟩) (atomRight ⟨8251,by decide⟩) := by
  have hs : atomSpan ⟨8251,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8251,by decide⟩ = (⟨267,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8251,by decide⟩ = (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8251_0_0j0
  · exact n8251_0_0j1
  · exact n8251_0_0j2
  · exact n8251_0_0j3
  · exact n8251_0_0j4
  · exact n8251_0_0j5
  · exact n8251_0_0j6
  · exact n8251_0_0j7
  · exact n8251_0_0j8
  · exact n8251_0_0j9
  · exact n8251_0_0j10
private theorem n8252_0_0j0 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t0
private theorem n8252_0_0j1 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t1
private theorem n8252_0_0j2 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t2
private theorem n8252_0_0j3 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t3
private theorem n8252_0_0j5 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t5
private theorem n8252_0_0j6 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8252_0_0v (fun _ => activeSpan133) n8252_0_0t6
private theorem n8252_0_0j7 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t7
private theorem n8252_0_0j8 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t8
private theorem n8252_0_0j9 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8252_0_0v (by simp) n8252_0_0t9
private theorem n8252_0_0j4 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8252_valid endpointValue8253_valid endpointPass8252_4
private theorem n8252_0_0j10 : SpanFeatureComponent (atomOwner ⟨8252,by decide⟩) 133 (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8252_valid endpointValue8253_valid endpointPass8252_10
theorem atomReplay8252 : Numerics.SpanFeatureBounds (atomOwner ⟨8252,by decide⟩) (atomSpan ⟨8252,by decide⟩) (atomLeft ⟨8252,by decide⟩) (atomRight ⟨8252,by decide⟩) := by
  have hs : atomSpan ⟨8252,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8252,by decide⟩ = (⟨30237179903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8252,by decide⟩ = (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8252_0_0j0
  · exact n8252_0_0j1
  · exact n8252_0_0j2
  · exact n8252_0_0j3
  · exact n8252_0_0j4
  · exact n8252_0_0j5
  · exact n8252_0_0j6
  · exact n8252_0_0j7
  · exact n8252_0_0j8
  · exact n8252_0_0j9
  · exact n8252_0_0j10
private theorem n8253_0_0j0 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t0
private theorem n8253_0_0j1 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t1
private theorem n8253_0_0j2 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t2
private theorem n8253_0_0j3 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t3
private theorem n8253_0_0j5 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t5
private theorem n8253_0_0j6 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8253_0_0v (fun _ => activeSpan133) n8253_0_0t6
private theorem n8253_0_0j7 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t7
private theorem n8253_0_0j8 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t8
private theorem n8253_0_0j9 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8253_0_0v (by simp) n8253_0_0t9
private theorem n8253_0_0j4 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8253_valid endpointValue8254_valid endpointPass8253_4
private theorem n8253_0_0j10 : SpanFeatureComponent (atomOwner ⟨8253,by decide⟩) 133 (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8253_valid endpointValue8254_valid endpointPass8253_10
theorem atomReplay8253 : Numerics.SpanFeatureBounds (atomOwner ⟨8253,by decide⟩) (atomSpan ⟨8253,by decide⟩) (atomLeft ⟨8253,by decide⟩) (atomRight ⟨8253,by decide⟩) := by
  have hs : atomSpan ⟨8253,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8253,by decide⟩ = (⟨3779702783,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8253,by decide⟩ = (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8253_0_0j0
  · exact n8253_0_0j1
  · exact n8253_0_0j2
  · exact n8253_0_0j3
  · exact n8253_0_0j4
  · exact n8253_0_0j5
  · exact n8253_0_0j6
  · exact n8253_0_0j7
  · exact n8253_0_0j8
  · exact n8253_0_0j9
  · exact n8253_0_0j10
private theorem n8254_0_0j0 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t0
private theorem n8254_0_0j1 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t1
private theorem n8254_0_0j2 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t2
private theorem n8254_0_0j3 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t3
private theorem n8254_0_0j5 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t5
private theorem n8254_0_0j6 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8254_0_0v (fun _ => activeSpan133) n8254_0_0t6
private theorem n8254_0_0j7 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t7
private theorem n8254_0_0j8 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t8
private theorem n8254_0_0j9 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8254_0_0v (by simp) n8254_0_0t9
private theorem n8254_0_0j4 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8254_valid endpointValue8255_valid endpointPass8254_4
private theorem n8254_0_0j10 : SpanFeatureComponent (atomOwner ⟨8254,by decide⟩) 133 (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) (⟨472476671,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8254_valid endpointValue8255_valid endpointPass8254_10
theorem atomReplay8254 : Numerics.SpanFeatureBounds (atomOwner ⟨8254,by decide⟩) (atomSpan ⟨8254,by decide⟩) (atomLeft ⟨8254,by decide⟩) (atomRight ⟨8254,by decide⟩) := by
  have hs : atomSpan ⟨8254,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8254,by decide⟩ = (⟨1119928319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8254,by decide⟩ = (⟨472476671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8254_0_0j0
  · exact n8254_0_0j1
  · exact n8254_0_0j2
  · exact n8254_0_0j3
  · exact n8254_0_0j4
  · exact n8254_0_0j5
  · exact n8254_0_0j6
  · exact n8254_0_0j7
  · exact n8254_0_0j8
  · exact n8254_0_0j9
  · exact n8254_0_0j10
private theorem n8255_0_0j0 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t0
private theorem n8255_0_0j1 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t1
private theorem n8255_0_0j2 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t2
private theorem n8255_0_0j3 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t3
private theorem n8255_0_0j5 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t5
private theorem n8255_0_0j6 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8255_0_0v (fun _ => activeSpan133) n8255_0_0t6
private theorem n8255_0_0j7 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t7
private theorem n8255_0_0j8 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t8
private theorem n8255_0_0j9 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8255_0_0v (by simp) n8255_0_0t9
private theorem n8255_0_0j4 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8255_valid endpointValue8256_valid endpointPass8255_4
private theorem n8255_0_0j10 : SpanFeatureComponent (atomOwner ⟨8255,by decide⟩) 133 (⟨472476671,707788800,by decide,by decide⟩ : ℚ) (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8255_valid endpointValue8256_valid endpointPass8255_10
theorem atomReplay8255 : Numerics.SpanFeatureBounds (atomOwner ⟨8255,by decide⟩) (atomSpan ⟨8255,by decide⟩) (atomLeft ⟨8255,by decide⟩) (atomRight ⟨8255,by decide⟩) := by
  have hs : atomSpan ⟨8255,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8255,by decide⟩ = (⟨472476671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8255,by decide⟩ = (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8255_0_0j0
  · exact n8255_0_0j1
  · exact n8255_0_0j2
  · exact n8255_0_0j3
  · exact n8255_0_0j4
  · exact n8255_0_0j5
  · exact n8255_0_0j6
  · exact n8255_0_0j7
  · exact n8255_0_0j8
  · exact n8255_0_0j9
  · exact n8255_0_0j10

theorem replayPart257 : CoversIndices AtomReplayed 8224 8256 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8224 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8224
  · intro h
    exact atomReplay8225
  · intro h
    exact atomReplay8226
  · intro h
    exact atomReplay8227
  · intro h
    exact atomReplay8228
  · intro h
    exact atomReplay8229
  · intro h
    exact atomReplay8230
  · intro h
    exact atomReplay8231
  · intro h
    exact atomReplay8232
  · intro h
    exact atomReplay8233
  · intro h
    exact atomReplay8234
  · intro h
    exact atomReplay8235
  · intro h
    exact atomReplay8236
  · intro h
    exact atomReplay8237
  · intro h
    exact atomReplay8238
  · intro h
    exact atomReplay8239
  · intro h
    exact atomReplay8240
  · intro h
    exact atomReplay8241
  · intro h
    exact atomReplay8242
  · intro h
    exact atomReplay8243
  · intro h
    exact atomReplay8244
  · intro h
    exact atomReplay8245
  · intro h
    exact atomReplay8246
  · intro h
    exact atomReplay8247
  · intro h
    exact atomReplay8248
  · intro h
    exact atomReplay8249
  · intro h
    exact atomReplay8250
  · intro h
    exact atomReplay8251
  · intro h
    exact atomReplay8252
  · intro h
    exact atomReplay8253
  · intro h
    exact atomReplay8254
  · intro h
    exact atomReplay8255
end Frankl.CertificateFeature
