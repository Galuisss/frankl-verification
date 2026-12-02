import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part012
import Frankl.CertificateFeatureReplay.Part010
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n384_0_0j0 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t0
private theorem n384_0_0j1 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t1
private theorem n384_0_0j2 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t2
private theorem n384_0_0j3 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t3
private theorem n384_0_0j5 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t5
private theorem n384_0_0j6 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n384_0_0v (fun _ => activeSpan0) n384_0_0t6
private theorem n384_0_0j7 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t7
private theorem n384_0_0j8 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t8
private theorem n384_0_0j9 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n384_0_0v (by simp) n384_0_0t9
private theorem n384_0_0j4 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue384_valid endpointValue385_valid endpointPass384_4
private theorem n384_0_0j10 : SpanFeatureComponent (atomOwner ⟨384,by decide⟩) 0 (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue384_valid endpointValue385_valid endpointPass384_10
theorem atomReplay384 : Numerics.SpanFeatureBounds (atomOwner ⟨384,by decide⟩) (atomSpan ⟨384,by decide⟩) (atomLeft ⟨384,by decide⟩) (atomRight ⟨384,by decide⟩) := by
  have hs : atomSpan ⟨384,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨384,by decide⟩ = (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨384,by decide⟩ = (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n384_0_0j0
  · exact n384_0_0j1
  · exact n384_0_0j2
  · exact n384_0_0j3
  · exact n384_0_0j4
  · exact n384_0_0j5
  · exact n384_0_0j6
  · exact n384_0_0j7
  · exact n384_0_0j8
  · exact n384_0_0j9
  · exact n384_0_0j10
private theorem n385_0_0j0 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t0
private theorem n385_0_0j1 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t1
private theorem n385_0_0j2 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t2
private theorem n385_0_0j3 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t3
private theorem n385_0_0j5 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t5
private theorem n385_0_0j6 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n385_0_0v (fun _ => activeSpan0) n385_0_0t6
private theorem n385_0_0j7 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t7
private theorem n385_0_0j8 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t8
private theorem n385_0_0j9 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n385_0_0v (by simp) n385_0_0t9
private theorem n385_0_0j4 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue385_valid endpointValue386_valid endpointPass385_4
private theorem n385_0_0j10 : SpanFeatureComponent (atomOwner ⟨385,by decide⟩) 0 (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) (⟨848691,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue385_valid endpointValue386_valid endpointPass385_10
theorem atomReplay385 : Numerics.SpanFeatureBounds (atomOwner ⟨385,by decide⟩) (atomSpan ⟨385,by decide⟩) (atomLeft ⟨385,by decide⟩) (atomRight ⟨385,by decide⟩) := by
  have hs : atomSpan ⟨385,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨385,by decide⟩ = (⟨14266367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨385,by decide⟩ = (⟨848691,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n385_0_0j0
  · exact n385_0_0j1
  · exact n385_0_0j2
  · exact n385_0_0j3
  · exact n385_0_0j4
  · exact n385_0_0j5
  · exact n385_0_0j6
  · exact n385_0_0j7
  · exact n385_0_0j8
  · exact n385_0_0j9
  · exact n385_0_0j10
private theorem n386_0_0j0 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t0
private theorem n386_0_0j1 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t1
private theorem n386_0_0j2 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t2
private theorem n386_0_0j3 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t3
private theorem n386_0_0j5 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t5
private theorem n386_0_0j6 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n386_0_0v (fun _ => activeSpan0) n386_0_0t6
private theorem n386_0_0j7 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t7
private theorem n386_0_0j8 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t8
private theorem n386_0_0j9 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n386_0_0v (by simp) n386_0_0t9
private theorem n386_0_0j4 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue386_valid endpointValue387_valid endpointPass386_4
private theorem n386_0_0j10 : SpanFeatureComponent (atomOwner ⟨386,by decide⟩) 0 (⟨848691,335544320,by decide,by decide⟩ : ℚ) (⟨1797119,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue386_valid endpointValue387_valid endpointPass386_10
theorem atomReplay386 : Numerics.SpanFeatureBounds (atomOwner ⟨386,by decide⟩) (atomSpan ⟨386,by decide⟩) (atomLeft ⟨386,by decide⟩) (atomRight ⟨386,by decide⟩) := by
  have hs : atomSpan ⟨386,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨386,by decide⟩ = (⟨848691,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨386,by decide⟩ = (⟨1797119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n386_0_0j0
  · exact n386_0_0j1
  · exact n386_0_0j2
  · exact n386_0_0j3
  · exact n386_0_0j4
  · exact n386_0_0j5
  · exact n386_0_0j6
  · exact n386_0_0j7
  · exact n386_0_0j8
  · exact n386_0_0j9
  · exact n386_0_0j10
private theorem n387_0_0j0 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t0
private theorem n387_0_0j1 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t1
private theorem n387_0_0j2 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t2
private theorem n387_0_0j3 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t3
private theorem n387_0_0j5 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t5
private theorem n387_0_0j6 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n387_0_0v (fun _ => activeSpan0) n387_0_0t6
private theorem n387_0_0j7 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t7
private theorem n387_0_0j8 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t8
private theorem n387_0_0j9 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n387_0_0v (by simp) n387_0_0t9
private theorem n387_0_0j4 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue387_valid endpointValue388_valid endpointPass387_4
private theorem n387_0_0j10 : SpanFeatureComponent (atomOwner ⟨387,by decide⟩) 0 (⟨1797119,707788800,by decide,by decide⟩ : ℚ) (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue387_valid endpointValue388_valid endpointPass387_10
theorem atomReplay387 : Numerics.SpanFeatureBounds (atomOwner ⟨387,by decide⟩) (atomSpan ⟨387,by decide⟩) (atomLeft ⟨387,by decide⟩) (atomRight ⟨387,by decide⟩) := by
  have hs : atomSpan ⟨387,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨387,by decide⟩ = (⟨1797119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨387,by decide⟩ = (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n387_0_0j0
  · exact n387_0_0j1
  · exact n387_0_0j2
  · exact n387_0_0j3
  · exact n387_0_0j4
  · exact n387_0_0j5
  · exact n387_0_0j6
  · exact n387_0_0j7
  · exact n387_0_0j8
  · exact n387_0_0j9
  · exact n387_0_0j10
private theorem n388_0_0j0 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t0
private theorem n388_0_0j1 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t1
private theorem n388_0_0j2 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t2
private theorem n388_0_0j3 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t3
private theorem n388_0_0j5 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t5
private theorem n388_0_0j6 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n388_0_0v (fun _ => activeSpan0) n388_0_0t6
private theorem n388_0_0j7 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t7
private theorem n388_0_0j8 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t8
private theorem n388_0_0j9 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n388_0_0v (by simp) n388_0_0t9
private theorem n388_0_0j4 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue388_valid endpointValue389_valid endpointPass388_4
private theorem n388_0_0j10 : SpanFeatureComponent (atomOwner ⟨388,by decide⟩) 0 (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) (⟨21463,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue388_valid endpointValue389_valid endpointPass388_10
theorem atomReplay388 : Numerics.SpanFeatureBounds (atomOwner ⟨388,by decide⟩) (atomSpan ⟨388,by decide⟩) (atomLeft ⟨388,by decide⟩) (atomRight ⟨388,by decide⟩) := by
  have hs : atomSpan ⟨388,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨388,by decide⟩ = (⟨115457923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨388,by decide⟩ = (⟨21463,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n388_0_0j0
  · exact n388_0_0j1
  · exact n388_0_0j2
  · exact n388_0_0j3
  · exact n388_0_0j4
  · exact n388_0_0j5
  · exact n388_0_0j6
  · exact n388_0_0j7
  · exact n388_0_0j8
  · exact n388_0_0j9
  · exact n388_0_0j10
private theorem n389_0_0j0 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t0
private theorem n389_0_0j1 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t1
private theorem n389_0_0j2 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t2
private theorem n389_0_0j3 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t3
private theorem n389_0_0j5 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t5
private theorem n389_0_0j6 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n389_0_0v (fun _ => activeSpan0) n389_0_0t6
private theorem n389_0_0j7 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t7
private theorem n389_0_0j8 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t8
private theorem n389_0_0j9 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n389_0_0v (by simp) n389_0_0t9
private theorem n389_0_0j4 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue389_valid endpointValue390_valid endpointPass389_4
private theorem n389_0_0j10 : SpanFeatureComponent (atomOwner ⟨389,by decide⟩) 0 (⟨21463,8388608,by decide,by decide⟩ : ℚ) (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue389_valid endpointValue390_valid endpointPass389_10
theorem atomReplay389 : Numerics.SpanFeatureBounds (atomOwner ⟨389,by decide⟩) (atomSpan ⟨389,by decide⟩) (atomLeft ⟨389,by decide⟩) (atomRight ⟨389,by decide⟩) := by
  have hs : atomSpan ⟨389,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨389,by decide⟩ = (⟨21463,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨389,by decide⟩ = (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n389_0_0j0
  · exact n389_0_0j1
  · exact n389_0_0j2
  · exact n389_0_0j3
  · exact n389_0_0j4
  · exact n389_0_0j5
  · exact n389_0_0j6
  · exact n389_0_0j7
  · exact n389_0_0j8
  · exact n389_0_0j9
  · exact n389_0_0j10
private theorem n390_0_0j0 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t0
private theorem n390_0_0j1 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t1
private theorem n390_0_0j2 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t2
private theorem n390_0_0j3 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t3
private theorem n390_0_0j5 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t5
private theorem n390_0_0j6 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n390_0_0v (fun _ => activeSpan0) n390_0_0t6
private theorem n390_0_0j7 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t7
private theorem n390_0_0j8 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t8
private theorem n390_0_0j9 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n390_0_0v (by simp) n390_0_0t9
private theorem n390_0_0j4 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue390_valid endpointValue391_valid endpointPass390_4
private theorem n390_0_0j10 : SpanFeatureComponent (atomOwner ⟨390,by decide⟩) 0 (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) (⟨45619,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue390_valid endpointValue391_valid endpointPass390_10
theorem atomReplay390 : Numerics.SpanFeatureBounds (atomOwner ⟨390,by decide⟩) (atomSpan ⟨390,by decide⟩) (atomLeft ⟨390,by decide⟩) (atomRight ⟨390,by decide⟩) := by
  have hs : atomSpan ⟨390,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨390,by decide⟩ = (⟨116342441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨390,by decide⟩ = (⟨45619,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n390_0_0j0
  · exact n390_0_0j1
  · exact n390_0_0j2
  · exact n390_0_0j3
  · exact n390_0_0j4
  · exact n390_0_0j5
  · exact n390_0_0j6
  · exact n390_0_0j7
  · exact n390_0_0j8
  · exact n390_0_0j9
  · exact n390_0_0j10
private theorem n391_0_0j0 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t0
private theorem n391_0_0j1 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t1
private theorem n391_0_0j2 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t2
private theorem n391_0_0j3 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t3
private theorem n391_0_0j5 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t5
private theorem n391_0_0j6 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n391_0_0v (fun _ => activeSpan0) n391_0_0t6
private theorem n391_0_0j7 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t7
private theorem n391_0_0j8 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t8
private theorem n391_0_0j9 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n391_0_0v (by simp) n391_0_0t9
private theorem n391_0_0j4 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue391_valid endpointValue392_valid endpointPass391_4
private theorem n391_0_0j10 : SpanFeatureComponent (atomOwner ⟨391,by decide⟩) 0 (⟨45619,17694720,by decide,by decide⟩ : ℚ) (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue391_valid endpointValue392_valid endpointPass391_10
theorem atomReplay391 : Numerics.SpanFeatureBounds (atomOwner ⟨391,by decide⟩) (atomSpan ⟨391,by decide⟩) (atomLeft ⟨391,by decide⟩) (atomRight ⟨391,by decide⟩) := by
  have hs : atomSpan ⟨391,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨391,by decide⟩ = (⟨45619,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨391,by decide⟩ = (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n391_0_0j0
  · exact n391_0_0j1
  · exact n391_0_0j2
  · exact n391_0_0j3
  · exact n391_0_0j4
  · exact n391_0_0j5
  · exact n391_0_0j6
  · exact n391_0_0j7
  · exact n391_0_0j8
  · exact n391_0_0j9
  · exact n391_0_0j10
private theorem n392_0_0j0 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t0
private theorem n392_0_0j1 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t1
private theorem n392_0_0j2 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t2
private theorem n392_0_0j3 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t3
private theorem n392_0_0j5 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t5
private theorem n392_0_0j6 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n392_0_0v (fun _ => activeSpan0) n392_0_0t6
private theorem n392_0_0j7 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t7
private theorem n392_0_0j8 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t8
private theorem n392_0_0j9 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n392_0_0v (by simp) n392_0_0t9
private theorem n392_0_0j4 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue392_valid endpointValue393_valid endpointPass392_4
private theorem n392_0_0j10 : SpanFeatureComponent (atomOwner ⟨392,by decide⟩) 0 (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue392_valid endpointValue393_valid endpointPass392_10
theorem atomReplay392 : Numerics.SpanFeatureBounds (atomOwner ⟨392,by decide⟩) (atomSpan ⟨392,by decide⟩) (atomLeft ⟨392,by decide⟩) (atomRight ⟨392,by decide⟩) := by
  have hs : atomSpan ⟨392,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨392,by decide⟩ = (⟨4341733,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨392,by decide⟩ = (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n392_0_0j0
  · exact n392_0_0j1
  · exact n392_0_0j2
  · exact n392_0_0j3
  · exact n392_0_0j4
  · exact n392_0_0j5
  · exact n392_0_0j6
  · exact n392_0_0j7
  · exact n392_0_0j8
  · exact n392_0_0j9
  · exact n392_0_0j10
private theorem n393_0_0j0 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t0
private theorem n393_0_0j1 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t1
private theorem n393_0_0j2 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t2
private theorem n393_0_0j3 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t3
private theorem n393_0_0j5 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t5
private theorem n393_0_0j6 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n393_0_0v (fun _ => activeSpan0) n393_0_0t6
private theorem n393_0_0j7 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t7
private theorem n393_0_0j8 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t8
private theorem n393_0_0j9 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n393_0_0v (by simp) n393_0_0t9
private theorem n393_0_0j4 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue393_valid endpointValue394_valid endpointPass393_4
private theorem n393_0_0j10 : SpanFeatureComponent (atomOwner ⟨393,by decide⟩) 0 (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue393_valid endpointValue394_valid endpointPass393_10
theorem atomReplay393 : Numerics.SpanFeatureBounds (atomOwner ⟨393,by decide⟩) (atomSpan ⟨393,by decide⟩) (atomLeft ⟨393,by decide⟩) (atomRight ⟨393,by decide⟩) := by
  have hs : atomSpan ⟨393,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨393,by decide⟩ = (⟨14708611,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨393,by decide⟩ = (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n393_0_0j0
  · exact n393_0_0j1
  · exact n393_0_0j2
  · exact n393_0_0j3
  · exact n393_0_0j4
  · exact n393_0_0j5
  · exact n393_0_0j6
  · exact n393_0_0j7
  · exact n393_0_0j8
  · exact n393_0_0j9
  · exact n393_0_0j10
private theorem n394_0_0j0 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t0
private theorem n394_0_0j1 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t1
private theorem n394_0_0j2 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t2
private theorem n394_0_0j3 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t3
private theorem n394_0_0j5 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t5
private theorem n394_0_0j6 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n394_0_0v (fun _ => activeSpan0) n394_0_0t6
private theorem n394_0_0j7 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t7
private theorem n394_0_0j8 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t8
private theorem n394_0_0j9 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n394_0_0v (by simp) n394_0_0t9
private theorem n394_0_0j4 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue394_valid endpointValue395_valid endpointPass394_4
private theorem n394_0_0j10 : SpanFeatureComponent (atomOwner ⟨394,by decide⟩) 0 (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) (⟨68607,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue394_valid endpointValue395_valid endpointPass394_10
theorem atomReplay394 : Numerics.SpanFeatureBounds (atomOwner ⟨394,by decide⟩) (atomSpan ⟨394,by decide⟩) (atomLeft ⟨394,by decide⟩) (atomRight ⟨394,by decide⟩) := by
  have hs : atomSpan ⟨394,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨394,by decide⟩ = (⟨4724437,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨394,by decide⟩ = (⟨68607,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n394_0_0j0
  · exact n394_0_0j1
  · exact n394_0_0j2
  · exact n394_0_0j3
  · exact n394_0_0j4
  · exact n394_0_0j5
  · exact n394_0_0j6
  · exact n394_0_0j7
  · exact n394_0_0j8
  · exact n394_0_0j9
  · exact n394_0_0j10
private theorem n395_0_0j0 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t0
private theorem n395_0_0j1 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t1
private theorem n395_0_0j2 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t2
private theorem n395_0_0j3 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t3
private theorem n395_0_0j5 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t5
private theorem n395_0_0j6 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n395_0_0v (fun _ => activeSpan0) n395_0_0t6
private theorem n395_0_0j7 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t7
private theorem n395_0_0j8 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t8
private theorem n395_0_0j9 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n395_0_0v (by simp) n395_0_0t9
private theorem n395_0_0j4 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue395_valid endpointValue396_valid endpointPass395_4
private theorem n395_0_0j10 : SpanFeatureComponent (atomOwner ⟨395,by decide⟩) 0 (⟨68607,26214400,by decide,by decide⟩ : ℚ) (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue395_valid endpointValue396_valid endpointPass395_10
theorem atomReplay395 : Numerics.SpanFeatureBounds (atomOwner ⟨395,by decide⟩) (atomSpan ⟨395,by decide⟩) (atomLeft ⟨395,by decide⟩) (atomRight ⟨395,by decide⟩) := by
  have hs : atomSpan ⟨395,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨395,by decide⟩ = (⟨68607,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨395,by decide⟩ = (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n395_0_0j0
  · exact n395_0_0j1
  · exact n395_0_0j2
  · exact n395_0_0j3
  · exact n395_0_0j4
  · exact n395_0_0j5
  · exact n395_0_0j6
  · exact n395_0_0j7
  · exact n395_0_0j8
  · exact n395_0_0j9
  · exact n395_0_0j10
private theorem n396_0_0j0 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t0
private theorem n396_0_0j1 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t1
private theorem n396_0_0j2 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t2
private theorem n396_0_0j3 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t3
private theorem n396_0_0j5 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t5
private theorem n396_0_0j6 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n396_0_0v (fun _ => activeSpan0) n396_0_0t6
private theorem n396_0_0j7 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t7
private theorem n396_0_0j8 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t8
private theorem n396_0_0j9 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n396_0_0v (by simp) n396_0_0t9
private theorem n396_0_0j4 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue396_valid endpointValue397_valid endpointPass396_4
private theorem n396_0_0j10 : SpanFeatureComponent (atomOwner ⟨396,by decide⟩) 0 (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) (⟨1175,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue396_valid endpointValue397_valid endpointPass396_10
theorem atomReplay396 : Numerics.SpanFeatureBounds (atomOwner ⟨396,by decide⟩) (atomSpan ⟨396,by decide⟩) (atomLeft ⟨396,by decide⟩) (atomRight ⟨396,by decide⟩) := by
  have hs : atomSpan ⟨396,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨396,by decide⟩ = (⟨14929577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨396,by decide⟩ = (⟨1175,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n396_0_0j0
  · exact n396_0_0j1
  · exact n396_0_0j2
  · exact n396_0_0j3
  · exact n396_0_0j4
  · exact n396_0_0j5
  · exact n396_0_0j6
  · exact n396_0_0j7
  · exact n396_0_0j8
  · exact n396_0_0j9
  · exact n396_0_0j10
private theorem n397_0_0j0 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t0
private theorem n397_0_0j1 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t1
private theorem n397_0_0j2 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t2
private theorem n397_0_0j3 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t3
private theorem n397_0_0j5 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t5
private theorem n397_0_0j6 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n397_0_0v (fun _ => activeSpan0) n397_0_0t6
private theorem n397_0_0j7 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t7
private theorem n397_0_0j8 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t8
private theorem n397_0_0j9 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n397_0_0v (by simp) n397_0_0t9
private theorem n397_0_0j4 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue397_valid endpointValue398_valid endpointPass397_4
private theorem n397_0_0j10 : SpanFeatureComponent (atomOwner ⟨397,by decide⟩) 0 (⟨1175,442368,by decide,by decide⟩ : ℚ) (⟨22445,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue397_valid endpointValue398_valid endpointPass397_10
theorem atomReplay397 : Numerics.SpanFeatureBounds (atomOwner ⟨397,by decide⟩) (atomSpan ⟨397,by decide⟩) (atomLeft ⟨397,by decide⟩) (atomRight ⟨397,by decide⟩) := by
  have hs : atomSpan ⟨397,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨397,by decide⟩ = (⟨1175,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨397,by decide⟩ = (⟨22445,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n397_0_0j0
  · exact n397_0_0j1
  · exact n397_0_0j2
  · exact n397_0_0j3
  · exact n397_0_0j4
  · exact n397_0_0j5
  · exact n397_0_0j6
  · exact n397_0_0j7
  · exact n397_0_0j8
  · exact n397_0_0j9
  · exact n397_0_0j10
private theorem n398_0_0j0 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t0
private theorem n398_0_0j1 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t1
private theorem n398_0_0j2 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t2
private theorem n398_0_0j3 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t3
private theorem n398_0_0j5 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t5
private theorem n398_0_0j6 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n398_0_0v (fun _ => activeSpan0) n398_0_0t6
private theorem n398_0_0j7 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t7
private theorem n398_0_0j8 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t8
private theorem n398_0_0j9 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n398_0_0v (by simp) n398_0_0t9
private theorem n398_0_0j4 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue398_valid endpointValue399_valid endpointPass398_4
private theorem n398_0_0j10 : SpanFeatureComponent (atomOwner ⟨398,by decide⟩) 0 (⟨22445,8388608,by decide,by decide⟩ : ℚ) (⟨1907587,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue398_valid endpointValue399_valid endpointPass398_10
theorem atomReplay398 : Numerics.SpanFeatureBounds (atomOwner ⟨398,by decide⟩) (atomSpan ⟨398,by decide⟩) (atomLeft ⟨398,by decide⟩) (atomRight ⟨398,by decide⟩) := by
  have hs : atomSpan ⟨398,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨398,by decide⟩ = (⟨22445,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨398,by decide⟩ = (⟨1907587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n398_0_0j0
  · exact n398_0_0j1
  · exact n398_0_0j2
  · exact n398_0_0j3
  · exact n398_0_0j4
  · exact n398_0_0j5
  · exact n398_0_0j6
  · exact n398_0_0j7
  · exact n398_0_0j8
  · exact n398_0_0j9
  · exact n398_0_0j10
private theorem n399_0_0j0 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t0
private theorem n399_0_0j1 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t1
private theorem n399_0_0j2 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t2
private theorem n399_0_0j3 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t3
private theorem n399_0_0j5 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t5
private theorem n399_0_0j6 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n399_0_0v (fun _ => activeSpan0) n399_0_0t6
private theorem n399_0_0j7 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t7
private theorem n399_0_0j8 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t8
private theorem n399_0_0j9 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n399_0_0v (by simp) n399_0_0t9
private theorem n399_0_0j4 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue399_valid endpointValue400_valid endpointPass399_4
private theorem n399_0_0j10 : SpanFeatureComponent (atomOwner ⟨399,by decide⟩) 0 (⟨1907587,707788800,by decide,by decide⟩ : ℚ) (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue399_valid endpointValue400_valid endpointPass399_10
theorem atomReplay399 : Numerics.SpanFeatureBounds (atomOwner ⟨399,by decide⟩) (atomSpan ⟨399,by decide⟩) (atomLeft ⟨399,by decide⟩) (atomRight ⟨399,by decide⟩) := by
  have hs : atomSpan ⟨399,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨399,by decide⟩ = (⟨1907587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨399,by decide⟩ = (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n399_0_0j0
  · exact n399_0_0j1
  · exact n399_0_0j2
  · exact n399_0_0j3
  · exact n399_0_0j4
  · exact n399_0_0j5
  · exact n399_0_0j6
  · exact n399_0_0j7
  · exact n399_0_0j8
  · exact n399_0_0j9
  · exact n399_0_0j10
private theorem n400_0_0j0 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t0
private theorem n400_0_0j1 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t1
private theorem n400_0_0j2 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t2
private theorem n400_0_0j3 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t3
private theorem n400_0_0j5 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t5
private theorem n400_0_0j6 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n400_0_0v (fun _ => activeSpan0) n400_0_0t6
private theorem n400_0_0j7 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t7
private theorem n400_0_0j8 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t8
private theorem n400_0_0j9 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n400_0_0v (by simp) n400_0_0t9
private theorem n400_0_0j4 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue400_valid endpointValue401_valid endpointPass400_4
private theorem n400_0_0j10 : SpanFeatureComponent (atomOwner ⟨400,by decide⟩) 0 (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) (⟨8959,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue400_valid endpointValue401_valid endpointPass400_10
theorem atomReplay400 : Numerics.SpanFeatureBounds (atomOwner ⟨400,by decide⟩) (atomSpan ⟨400,by decide⟩) (atomLeft ⟨400,by decide⟩) (atomRight ⟨400,by decide⟩) := by
  have hs : atomSpan ⟨400,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨400,by decide⟩ = (⟨15370957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨400,by decide⟩ = (⟨8959,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n400_0_0j0
  · exact n400_0_0j1
  · exact n400_0_0j2
  · exact n400_0_0j3
  · exact n400_0_0j4
  · exact n400_0_0j5
  · exact n400_0_0j6
  · exact n400_0_0j7
  · exact n400_0_0j8
  · exact n400_0_0j9
  · exact n400_0_0j10
private theorem n401_0_0j0 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t0
private theorem n401_0_0j1 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t1
private theorem n401_0_0j2 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t2
private theorem n401_0_0j3 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t3
private theorem n401_0_0j5 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t5
private theorem n401_0_0j6 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n401_0_0v (fun _ => activeSpan0) n401_0_0t6
private theorem n401_0_0j7 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t7
private theorem n401_0_0j8 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t8
private theorem n401_0_0j9 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n401_0_0v (by simp) n401_0_0t9
private theorem n401_0_0j4 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue401_valid endpointValue402_valid endpointPass401_4
private theorem n401_0_0j10 : SpanFeatureComponent (atomOwner ⟨401,by decide⟩) 0 (⟨8959,3276800,by decide,by decide⟩ : ℚ) (⟨623651,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue401_valid endpointValue402_valid endpointPass401_10
theorem atomReplay401 : Numerics.SpanFeatureBounds (atomOwner ⟨401,by decide⟩) (atomSpan ⟨401,by decide⟩) (atomLeft ⟨401,by decide⟩) (atomRight ⟨401,by decide⟩) := by
  have hs : atomSpan ⟨401,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨401,by decide⟩ = (⟨8959,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨401,by decide⟩ = (⟨623651,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n401_0_0j0
  · exact n401_0_0j1
  · exact n401_0_0j2
  · exact n401_0_0j3
  · exact n401_0_0j4
  · exact n401_0_0j5
  · exact n401_0_0j6
  · exact n401_0_0j7
  · exact n401_0_0j8
  · exact n401_0_0j9
  · exact n401_0_0j10
private theorem n402_0_0j0 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t0
private theorem n402_0_0j1 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t1
private theorem n402_0_0j2 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t2
private theorem n402_0_0j3 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t3
private theorem n402_0_0j5 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t5
private theorem n402_0_0j6 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n402_0_0v (fun _ => activeSpan0) n402_0_0t6
private theorem n402_0_0j7 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t7
private theorem n402_0_0j8 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t8
private theorem n402_0_0j9 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n402_0_0v (by simp) n402_0_0t9
private theorem n402_0_0j4 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue402_valid endpointValue403_valid endpointPass402_4
private theorem n402_0_0j10 : SpanFeatureComponent (atomOwner ⟨402,by decide⟩) 0 (⟨623651,226492416,by decide,by decide⟩ : ℚ) (⟨392533,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue402_valid endpointValue403_valid endpointPass402_10
theorem atomReplay402 : Numerics.SpanFeatureBounds (atomOwner ⟨402,by decide⟩) (atomSpan ⟨402,by decide⟩) (atomLeft ⟨402,by decide⟩) (atomRight ⟨402,by decide⟩) := by
  have hs : atomSpan ⟨402,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨402,by decide⟩ = (⟨623651,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨402,by decide⟩ = (⟨392533,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n402_0_0j0
  · exact n402_0_0j1
  · exact n402_0_0j2
  · exact n402_0_0j3
  · exact n402_0_0j4
  · exact n402_0_0j5
  · exact n402_0_0j6
  · exact n402_0_0j7
  · exact n402_0_0j8
  · exact n402_0_0j9
  · exact n402_0_0j10
private theorem n403_0_0j0 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t0
private theorem n403_0_0j1 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t1
private theorem n403_0_0j2 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t2
private theorem n403_0_0j3 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t3
private theorem n403_0_0j5 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t5
private theorem n403_0_0j6 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n403_0_0v (fun _ => activeSpan0) n403_0_0t6
private theorem n403_0_0j7 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t7
private theorem n403_0_0j8 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t8
private theorem n403_0_0j9 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n403_0_0v (by simp) n403_0_0t9
private theorem n403_0_0j4 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue403_valid endpointValue404_valid endpointPass403_4
private theorem n403_0_0j10 : SpanFeatureComponent (atomOwner ⟨403,by decide⟩) 0 (⟨392533,141557760,by decide,by decide⟩ : ℚ) (⟨585603,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue403_valid endpointValue404_valid endpointPass403_10
theorem atomReplay403 : Numerics.SpanFeatureBounds (atomOwner ⟨403,by decide⟩) (atomSpan ⟨403,by decide⟩) (atomLeft ⟨403,by decide⟩) (atomRight ⟨403,by decide⟩) := by
  have hs : atomSpan ⟨403,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨403,by decide⟩ = (⟨392533,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨403,by decide⟩ = (⟨585603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n403_0_0j0
  · exact n403_0_0j1
  · exact n403_0_0j2
  · exact n403_0_0j3
  · exact n403_0_0j4
  · exact n403_0_0j5
  · exact n403_0_0j6
  · exact n403_0_0j7
  · exact n403_0_0j8
  · exact n403_0_0j9
  · exact n403_0_0j10
private theorem n404_0_0j0 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t0
private theorem n404_0_0j1 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t1
private theorem n404_0_0j2 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t2
private theorem n404_0_0j3 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t3
private theorem n404_0_0j5 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t5
private theorem n404_0_0j6 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n404_0_0v (fun _ => activeSpan0) n404_0_0t6
private theorem n404_0_0j7 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t7
private theorem n404_0_0j8 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t8
private theorem n404_0_0j9 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n404_0_0v (by simp) n404_0_0t9
private theorem n404_0_0j4 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue404_valid endpointValue405_valid endpointPass404_4
private theorem n404_0_0j10 : SpanFeatureComponent (atomOwner ⟨404,by decide⟩) 0 (⟨585603,209715200,by decide,by decide⟩ : ℚ) (⟨3887,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue404_valid endpointValue405_valid endpointPass404_10
theorem atomReplay404 : Numerics.SpanFeatureBounds (atomOwner ⟨404,by decide⟩) (atomSpan ⟨404,by decide⟩) (atomLeft ⟨404,by decide⟩) (atomRight ⟨404,by decide⟩) := by
  have hs : atomSpan ⟨404,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨404,by decide⟩ = (⟨585603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨404,by decide⟩ = (⟨3887,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n404_0_0j0
  · exact n404_0_0j1
  · exact n404_0_0j2
  · exact n404_0_0j3
  · exact n404_0_0j4
  · exact n404_0_0j5
  · exact n404_0_0j6
  · exact n404_0_0j7
  · exact n404_0_0j8
  · exact n404_0_0j9
  · exact n404_0_0j10
private theorem n405_0_0j0 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t0
private theorem n405_0_0j1 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t1
private theorem n405_0_0j2 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t2
private theorem n405_0_0j3 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t3
private theorem n405_0_0j5 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t5
private theorem n405_0_0j6 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n405_0_0v (fun _ => activeSpan0) n405_0_0t6
private theorem n405_0_0j7 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t7
private theorem n405_0_0j8 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t8
private theorem n405_0_0j9 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n405_0_0v (by simp) n405_0_0t9
private theorem n405_0_0j4 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue405_valid endpointValue406_valid endpointPass405_4
private theorem n405_0_0j10 : SpanFeatureComponent (atomOwner ⟨405,by decide⟩) 0 (⟨3887,1382400,by decide,by decide⟩ : ℚ) (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue405_valid endpointValue406_valid endpointPass405_10
theorem atomReplay405 : Numerics.SpanFeatureBounds (atomOwner ⟨405,by decide⟩) (atomSpan ⟨405,by decide⟩) (atomLeft ⟨405,by decide⟩) (atomRight ⟨405,by decide⟩) := by
  have hs : atomSpan ⟨405,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨405,by decide⟩ = (⟨3887,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨405,by decide⟩ = (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n405_0_0j0
  · exact n405_0_0j1
  · exact n405_0_0j2
  · exact n405_0_0j3
  · exact n405_0_0j4
  · exact n405_0_0j5
  · exact n405_0_0j6
  · exact n405_0_0j7
  · exact n405_0_0j8
  · exact n405_0_0j9
  · exact n405_0_0j10
private theorem n406_0_0j0 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t0
private theorem n406_0_0j1 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t1
private theorem n406_0_0j2 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t2
private theorem n406_0_0j3 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t3
private theorem n406_0_0j5 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t5
private theorem n406_0_0j6 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n406_0_0v (fun _ => activeSpan0) n406_0_0t6
private theorem n406_0_0j7 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t7
private theorem n406_0_0j8 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t8
private theorem n406_0_0j9 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n406_0_0v (by simp) n406_0_0t9
private theorem n406_0_0j4 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue406_valid endpointValue407_valid endpointPass406_4
private theorem n406_0_0j10 : SpanFeatureComponent (atomOwner ⟨406,by decide⟩) 0 (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) (⟨2989,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue406_valid endpointValue407_valid endpointPass406_10
theorem atomReplay406 : Numerics.SpanFeatureBounds (atomOwner ⟨406,by decide⟩) (atomSpan ⟨406,by decide⟩) (atomLeft ⟨406,by decide⟩) (atomRight ⟨406,by decide⟩) := by
  have hs : atomSpan ⟨406,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨406,by decide⟩ = (⟨16030927,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨406,by decide⟩ = (⟨2989,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n406_0_0j0
  · exact n406_0_0j1
  · exact n406_0_0j2
  · exact n406_0_0j3
  · exact n406_0_0j4
  · exact n406_0_0j5
  · exact n406_0_0j6
  · exact n406_0_0j7
  · exact n406_0_0j8
  · exact n406_0_0j9
  · exact n406_0_0j10
private theorem n407_0_0j0 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t0
private theorem n407_0_0j1 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t1
private theorem n407_0_0j2 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t2
private theorem n407_0_0j3 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t3
private theorem n407_0_0j5 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t5
private theorem n407_0_0j6 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n407_0_0v (fun _ => activeSpan0) n407_0_0t6
private theorem n407_0_0j7 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t7
private theorem n407_0_0j8 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t8
private theorem n407_0_0j9 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n407_0_0v (by simp) n407_0_0t9
private theorem n407_0_0j4 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue407_valid endpointValue408_valid endpointPass407_4
private theorem n407_0_0j10 : SpanFeatureComponent (atomOwner ⟨407,by decide⟩) 0 (⟨2989,1048576,by decide,by decide⟩ : ℚ) (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue407_valid endpointValue408_valid endpointPass407_10
theorem atomReplay407 : Numerics.SpanFeatureBounds (atomOwner ⟨407,by decide⟩) (atomSpan ⟨407,by decide⟩) (atomLeft ⟨407,by decide⟩) (atomRight ⟨407,by decide⟩) := by
  have hs : atomSpan ⟨407,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨407,by decide⟩ = (⟨2989,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨407,by decide⟩ = (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n407_0_0j0
  · exact n407_0_0j1
  · exact n407_0_0j2
  · exact n407_0_0j3
  · exact n407_0_0j4
  · exact n407_0_0j5
  · exact n407_0_0j6
  · exact n407_0_0j7
  · exact n407_0_0j8
  · exact n407_0_0j9
  · exact n407_0_0j10
private theorem n408_0_0j0 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t0
private theorem n408_0_0j1 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t1
private theorem n408_0_0j2 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t2
private theorem n408_0_0j3 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t3
private theorem n408_0_0j5 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t5
private theorem n408_0_0j6 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n408_0_0v (fun _ => activeSpan0) n408_0_0t6
private theorem n408_0_0j7 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t7
private theorem n408_0_0j8 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t8
private theorem n408_0_0j9 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n408_0_0v (by simp) n408_0_0t9
private theorem n408_0_0j4 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue408_valid endpointValue409_valid endpointPass408_4
private theorem n408_0_0j10 : SpanFeatureComponent (atomOwner ⟨408,by decide⟩) 0 (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) (⟨255619,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue408_valid endpointValue409_valid endpointPass408_10
theorem atomReplay408 : Numerics.SpanFeatureBounds (atomOwner ⟨408,by decide⟩) (atomSpan ⟨408,by decide⟩) (atomLeft ⟨408,by decide⟩) (atomRight ⟨408,by decide⟩) := by
  have hs : atomSpan ⟨408,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨408,by decide⟩ = (⟨3250033,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨408,by decide⟩ = (⟨255619,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n408_0_0j0
  · exact n408_0_0j1
  · exact n408_0_0j2
  · exact n408_0_0j3
  · exact n408_0_0j4
  · exact n408_0_0j5
  · exact n408_0_0j6
  · exact n408_0_0j7
  · exact n408_0_0j8
  · exact n408_0_0j9
  · exact n408_0_0j10
private theorem n409_0_0j0 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t0
private theorem n409_0_0j1 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t1
private theorem n409_0_0j2 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t2
private theorem n409_0_0j3 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t3
private theorem n409_0_0j5 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t5
private theorem n409_0_0j6 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n409_0_0v (fun _ => activeSpan0) n409_0_0t6
private theorem n409_0_0j7 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t7
private theorem n409_0_0j8 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t8
private theorem n409_0_0j9 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n409_0_0v (by simp) n409_0_0t9
private theorem n409_0_0j4 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue409_valid endpointValue410_valid endpointPass409_4
private theorem n409_0_0j10 : SpanFeatureComponent (atomOwner ⟨409,by decide⟩) 0 (⟨255619,88473600,by decide,by decide⟩ : ℚ) (⟨609961,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue409_valid endpointValue410_valid endpointPass409_10
theorem atomReplay409 : Numerics.SpanFeatureBounds (atomOwner ⟨409,by decide⟩) (atomSpan ⟨409,by decide⟩) (atomLeft ⟨409,by decide⟩) (atomRight ⟨409,by decide⟩) := by
  have hs : atomSpan ⟨409,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨409,by decide⟩ = (⟨255619,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨409,by decide⟩ = (⟨609961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n409_0_0j0
  · exact n409_0_0j1
  · exact n409_0_0j2
  · exact n409_0_0j3
  · exact n409_0_0j4
  · exact n409_0_0j5
  · exact n409_0_0j6
  · exact n409_0_0j7
  · exact n409_0_0j8
  · exact n409_0_0j9
  · exact n409_0_0j10
private theorem n410_0_0j0 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t0
private theorem n410_0_0j1 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t1
private theorem n410_0_0j2 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t2
private theorem n410_0_0j3 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t3
private theorem n410_0_0j5 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t5
private theorem n410_0_0j6 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n410_0_0v (fun _ => activeSpan0) n410_0_0t6
private theorem n410_0_0j7 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t7
private theorem n410_0_0j8 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t8
private theorem n410_0_0j9 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n410_0_0v (by simp) n410_0_0t9
private theorem n410_0_0j4 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue410_valid endpointValue411_valid endpointPass410_4
private theorem n410_0_0j10 : SpanFeatureComponent (atomOwner ⟨410,by decide⟩) 0 (⟨609961,209715200,by decide,by decide⟩ : ℚ) (⟨2072269,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue410_valid endpointValue411_valid endpointPass410_10
theorem atomReplay410 : Numerics.SpanFeatureBounds (atomOwner ⟨410,by decide⟩) (atomSpan ⟨410,by decide⟩) (atomLeft ⟨410,by decide⟩) (atomRight ⟨410,by decide⟩) := by
  have hs : atomSpan ⟨410,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨410,by decide⟩ = (⟨609961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨410,by decide⟩ = (⟨2072269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n410_0_0j0
  · exact n410_0_0j1
  · exact n410_0_0j2
  · exact n410_0_0j3
  · exact n410_0_0j4
  · exact n410_0_0j5
  · exact n410_0_0j6
  · exact n410_0_0j7
  · exact n410_0_0j8
  · exact n410_0_0j9
  · exact n410_0_0j10
private theorem n411_0_0j0 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t0
private theorem n411_0_0j1 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t1
private theorem n411_0_0j2 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t2
private theorem n411_0_0j3 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t3
private theorem n411_0_0j5 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t5
private theorem n411_0_0j6 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n411_0_0v (fun _ => activeSpan0) n411_0_0t6
private theorem n411_0_0j7 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t7
private theorem n411_0_0j8 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t8
private theorem n411_0_0j9 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n411_0_0v (by simp) n411_0_0t9
private theorem n411_0_0j4 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue411_valid endpointValue412_valid endpointPass411_4
private theorem n411_0_0j10 : SpanFeatureComponent (atomOwner ⟨411,by decide⟩) 0 (⟨2072269,707788800,by decide,by decide⟩ : ℚ) (⟨667489,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue411_valid endpointValue412_valid endpointPass411_10
theorem atomReplay411 : Numerics.SpanFeatureBounds (atomOwner ⟨411,by decide⟩) (atomSpan ⟨411,by decide⟩) (atomLeft ⟨411,by decide⟩) (atomRight ⟨411,by decide⟩) := by
  have hs : atomSpan ⟨411,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨411,by decide⟩ = (⟨2072269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨411,by decide⟩ = (⟨667489,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n411_0_0j0
  · exact n411_0_0j1
  · exact n411_0_0j2
  · exact n411_0_0j3
  · exact n411_0_0j4
  · exact n411_0_0j5
  · exact n411_0_0j6
  · exact n411_0_0j7
  · exact n411_0_0j8
  · exact n411_0_0j9
  · exact n411_0_0j10
private theorem n412_0_0j0 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t0
private theorem n412_0_0j1 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t1
private theorem n412_0_0j2 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t2
private theorem n412_0_0j3 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t3
private theorem n412_0_0j5 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t5
private theorem n412_0_0j6 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n412_0_0v (fun _ => activeSpan0) n412_0_0t6
private theorem n412_0_0j7 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t7
private theorem n412_0_0j8 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t8
private theorem n412_0_0j9 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n412_0_0v (by simp) n412_0_0t9
private theorem n412_0_0j4 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue412_valid endpointValue413_valid endpointPass412_4
private theorem n412_0_0j10 : SpanFeatureComponent (atomOwner ⟨412,by decide⟩) 0 (⟨667489,226492416,by decide,by decide⟩ : ℚ) (⟨243,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue412_valid endpointValue413_valid endpointPass412_10
theorem atomReplay412 : Numerics.SpanFeatureBounds (atomOwner ⟨412,by decide⟩) (atomSpan ⟨412,by decide⟩) (atomLeft ⟨412,by decide⟩) (atomRight ⟨412,by decide⟩) := by
  have hs : atomSpan ⟨412,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨412,by decide⟩ = (⟨667489,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨412,by decide⟩ = (⟨243,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n412_0_0j0
  · exact n412_0_0j1
  · exact n412_0_0j2
  · exact n412_0_0j3
  · exact n412_0_0j4
  · exact n412_0_0j5
  · exact n412_0_0j6
  · exact n412_0_0j7
  · exact n412_0_0j8
  · exact n412_0_0j9
  · exact n412_0_0j10
private theorem n413_0_0j0 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t0
private theorem n413_0_0j1 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t1
private theorem n413_0_0j2 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t2
private theorem n413_0_0j3 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t3
private theorem n413_0_0j5 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t5
private theorem n413_0_0j6 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n413_0_0v (fun _ => activeSpan0) n413_0_0t6
private theorem n413_0_0j7 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t7
private theorem n413_0_0j8 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t8
private theorem n413_0_0j9 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n413_0_0v (by simp) n413_0_0t9
private theorem n413_0_0j4 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue413_valid endpointValue414_valid endpointPass413_4
private theorem n413_0_0j10 : SpanFeatureComponent (atomOwner ⟨413,by decide⟩) 0 (⟨243,81920,by decide,by decide⟩ : ℚ) (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue413_valid endpointValue414_valid endpointPass413_10
theorem atomReplay413 : Numerics.SpanFeatureBounds (atomOwner ⟨413,by decide⟩) (atomSpan ⟨413,by decide⟩) (atomLeft ⟨413,by decide⟩) (atomRight ⟨413,by decide⟩) := by
  have hs : atomSpan ⟨413,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨413,by decide⟩ = (⟨243,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨413,by decide⟩ = (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n413_0_0j0
  · exact n413_0_0j1
  · exact n413_0_0j2
  · exact n413_0_0j3
  · exact n413_0_0j4
  · exact n413_0_0j5
  · exact n413_0_0j6
  · exact n413_0_0j7
  · exact n413_0_0j8
  · exact n413_0_0j9
  · exact n413_0_0j10
private theorem n414_0_0j0 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t0
private theorem n414_0_0j1 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t1
private theorem n414_0_0j2 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t2
private theorem n414_0_0j3 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t3
private theorem n414_0_0j5 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t5
private theorem n414_0_0j6 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n414_0_0v (fun _ => activeSpan0) n414_0_0t6
private theorem n414_0_0j7 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t7
private theorem n414_0_0j8 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t8
private theorem n414_0_0j9 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n414_0_0v (by simp) n414_0_0t9
private theorem n414_0_0j4 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue414_valid endpointValue415_valid endpointPass414_4
private theorem n414_0_0j10 : SpanFeatureComponent (atomOwner ⟨414,by decide⟩) 0 (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) (⟨2126699,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue414_valid endpointValue415_valid endpointPass414_10
theorem atomReplay414 : Numerics.SpanFeatureBounds (atomOwner ⟨414,by decide⟩) (atomSpan ⟨414,by decide⟩) (atomLeft ⟨414,by decide⟩) (atomRight ⟨414,by decide⟩) := by
  have hs : atomSpan ⟨414,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨414,by decide⟩ = (⟨16904951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨414,by decide⟩ = (⟨2126699,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n414_0_0j0
  · exact n414_0_0j1
  · exact n414_0_0j2
  · exact n414_0_0j3
  · exact n414_0_0j4
  · exact n414_0_0j5
  · exact n414_0_0j6
  · exact n414_0_0j7
  · exact n414_0_0j8
  · exact n414_0_0j9
  · exact n414_0_0j10
private theorem n415_0_0j0 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t0
private theorem n415_0_0j1 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t1
private theorem n415_0_0j2 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t2
private theorem n415_0_0j3 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t3
private theorem n415_0_0j5 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t5
private theorem n415_0_0j6 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n415_0_0v (fun _ => activeSpan0) n415_0_0t6
private theorem n415_0_0j7 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t7
private theorem n415_0_0j8 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t8
private theorem n415_0_0j9 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n415_0_0v (by simp) n415_0_0t9
private theorem n415_0_0j4 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue415_valid endpointValue416_valid endpointPass415_4
private theorem n415_0_0j10 : SpanFeatureComponent (atomOwner ⟨415,by decide⟩) 0 (⟨2126699,707788800,by decide,by decide⟩ : ℚ) (⟨634151,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue415_valid endpointValue416_valid endpointPass415_10
theorem atomReplay415 : Numerics.SpanFeatureBounds (atomOwner ⟨415,by decide⟩) (atomSpan ⟨415,by decide⟩) (atomLeft ⟨415,by decide⟩) (atomRight ⟨415,by decide⟩) := by
  have hs : atomSpan ⟨415,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨415,by decide⟩ = (⟨2126699,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨415,by decide⟩ = (⟨634151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n415_0_0j0
  · exact n415_0_0j1
  · exact n415_0_0j2
  · exact n415_0_0j3
  · exact n415_0_0j4
  · exact n415_0_0j5
  · exact n415_0_0j6
  · exact n415_0_0j7
  · exact n415_0_0j8
  · exact n415_0_0j9
  · exact n415_0_0j10

theorem replayPart12 : CoversIndices AtomReplayed 384 416 := by
  refine coversIndices_of_fin (P := AtomReplayed) 384 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay384
  · intro h
    exact atomReplay385
  · intro h
    exact atomReplay386
  · intro h
    exact atomReplay387
  · intro h
    exact atomReplay388
  · intro h
    exact atomReplay389
  · intro h
    exact atomReplay390
  · intro h
    exact atomReplay391
  · intro h
    exact atomReplay392
  · intro h
    exact atomReplay393
  · intro h
    exact atomReplay394
  · intro h
    exact atomReplay395
  · intro h
    exact atomReplay396
  · intro h
    exact atomReplay397
  · intro h
    exact atomReplay398
  · intro h
    exact atomReplay399
  · intro h
    exact atomReplay400
  · intro h
    exact atomReplay401
  · intro h
    exact atomReplay402
  · intro h
    exact atomReplay403
  · intro h
    exact atomReplay404
  · intro h
    exact atomReplay405
  · intro h
    exact atomReplay406
  · intro h
    exact atomReplay407
  · intro h
    exact atomReplay408
  · intro h
    exact atomReplay409
  · intro h
    exact atomReplay410
  · intro h
    exact atomReplay411
  · intro h
    exact atomReplay412
  · intro h
    exact atomReplay413
  · intro h
    exact atomReplay414
  · intro h
    exact atomReplay415
end Frankl.CertificateFeature
