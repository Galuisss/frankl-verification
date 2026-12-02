import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part003
import Frankl.CertificateFeatureReplay.Part001
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n96_0_0j0 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t0
private theorem n96_0_0j1 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t1
private theorem n96_0_0j2 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t2
private theorem n96_0_0j3 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t3
private theorem n96_0_0j5 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t5
private theorem n96_0_0j6 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n96_0_0v (fun _ => activeSpan0) n96_0_0t6
private theorem n96_0_0j7 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t7
private theorem n96_0_0j8 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t8
private theorem n96_0_0j9 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n96_0_0v (by simp) n96_0_0t9
private theorem n96_0_0j4 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue96_valid endpointValue97_valid endpointPass96_4
private theorem n96_0_0j10 : SpanFeatureComponent (atomOwner ⟨96,by decide⟩) 0 (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue96_valid endpointValue97_valid endpointPass96_10
theorem atomReplay96 : Numerics.SpanFeatureBounds (atomOwner ⟨96,by decide⟩) (atomSpan ⟨96,by decide⟩) (atomLeft ⟨96,by decide⟩) (atomRight ⟨96,by decide⟩) := by
  have hs : atomSpan ⟨96,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨96,by decide⟩ = (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨96,by decide⟩ = (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n96_0_0j0
  · exact n96_0_0j1
  · exact n96_0_0j2
  · exact n96_0_0j3
  · exact n96_0_0j4
  · exact n96_0_0j5
  · exact n96_0_0j6
  · exact n96_0_0j7
  · exact n96_0_0j8
  · exact n96_0_0j9
  · exact n96_0_0j10
private theorem n97_0_0j0 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t0
private theorem n97_0_0j1 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t1
private theorem n97_0_0j2 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t2
private theorem n97_0_0j3 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t3
private theorem n97_0_0j5 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t5
private theorem n97_0_0j6 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n97_0_0v (fun _ => activeSpan0) n97_0_0t6
private theorem n97_0_0j7 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t7
private theorem n97_0_0j8 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t8
private theorem n97_0_0j9 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n97_0_0v (by simp) n97_0_0t9
private theorem n97_0_0j4 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue97_valid endpointValue98_valid endpointPass97_4
private theorem n97_0_0j10 : SpanFeatureComponent (atomOwner ⟨97,by decide⟩) 0 (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) (⟨382239,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue97_valid endpointValue98_valid endpointPass97_10
theorem atomReplay97 : Numerics.SpanFeatureBounds (atomOwner ⟨97,by decide⟩) (atomSpan ⟨97,by decide⟩) (atomLeft ⟨97,by decide⟩) (atomRight ⟨97,by decide⟩) := by
  have hs : atomSpan ⟨97,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨97,by decide⟩ = (⟨1265327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨97,by decide⟩ = (⟨382239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n97_0_0j0
  · exact n97_0_0j1
  · exact n97_0_0j2
  · exact n97_0_0j3
  · exact n97_0_0j4
  · exact n97_0_0j5
  · exact n97_0_0j6
  · exact n97_0_0j7
  · exact n97_0_0j8
  · exact n97_0_0j9
  · exact n97_0_0j10
private theorem n98_0_0j0 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t0
private theorem n98_0_0j1 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t1
private theorem n98_0_0j2 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t2
private theorem n98_0_0j3 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t3
private theorem n98_0_0j5 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t5
private theorem n98_0_0j6 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n98_0_0v (fun _ => activeSpan0) n98_0_0t6
private theorem n98_0_0j7 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t7
private theorem n98_0_0j8 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t8
private theorem n98_0_0j9 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n98_0_0v (by simp) n98_0_0t9
private theorem n98_0_0j4 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue98_valid endpointValue99_valid endpointPass98_4
private theorem n98_0_0j10 : SpanFeatureComponent (atomOwner ⟨98,by decide⟩) 0 (⟨382239,1677721600,by decide,by decide⟩ : ℚ) (⟨6575,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue98_valid endpointValue99_valid endpointPass98_10
theorem atomReplay98 : Numerics.SpanFeatureBounds (atomOwner ⟨98,by decide⟩) (atomSpan ⟨98,by decide⟩) (atomLeft ⟨98,by decide⟩) (atomRight ⟨98,by decide⟩) := by
  have hs : atomSpan ⟨98,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨98,by decide⟩ = (⟨382239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨98,by decide⟩ = (⟨6575,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n98_0_0j0
  · exact n98_0_0j1
  · exact n98_0_0j2
  · exact n98_0_0j3
  · exact n98_0_0j4
  · exact n98_0_0j5
  · exact n98_0_0j6
  · exact n98_0_0j7
  · exact n98_0_0j8
  · exact n98_0_0j9
  · exact n98_0_0j10
private theorem n99_0_0j0 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t0
private theorem n99_0_0j1 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t1
private theorem n99_0_0j2 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t2
private theorem n99_0_0j3 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t3
private theorem n99_0_0j5 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t5
private theorem n99_0_0j6 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n99_0_0v (fun _ => activeSpan0) n99_0_0t6
private theorem n99_0_0j7 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t7
private theorem n99_0_0j8 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t8
private theorem n99_0_0j9 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n99_0_0v (by simp) n99_0_0t9
private theorem n99_0_0j4 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue99_valid endpointValue100_valid endpointPass99_4
private theorem n99_0_0j10 : SpanFeatureComponent (atomOwner ⟨99,by decide⟩) 0 (⟨6575,28311552,by decide,by decide⟩ : ℚ) (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue99_valid endpointValue100_valid endpointPass99_10
theorem atomReplay99 : Numerics.SpanFeatureBounds (atomOwner ⟨99,by decide⟩) (atomSpan ⟨99,by decide⟩) (atomLeft ⟨99,by decide⟩) (atomRight ⟨99,by decide⟩) := by
  have hs : atomSpan ⟨99,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨99,by decide⟩ = (⟨6575,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨99,by decide⟩ = (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n99_0_0j0
  · exact n99_0_0j1
  · exact n99_0_0j2
  · exact n99_0_0j3
  · exact n99_0_0j4
  · exact n99_0_0j5
  · exact n99_0_0j6
  · exact n99_0_0j7
  · exact n99_0_0j8
  · exact n99_0_0j9
  · exact n99_0_0j10
private theorem n100_0_0j0 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t0
private theorem n100_0_0j1 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t1
private theorem n100_0_0j2 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t2
private theorem n100_0_0j3 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t3
private theorem n100_0_0j5 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t5
private theorem n100_0_0j6 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n100_0_0v (fun _ => activeSpan0) n100_0_0t6
private theorem n100_0_0j7 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t7
private theorem n100_0_0j8 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t8
private theorem n100_0_0j9 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n100_0_0v (by simp) n100_0_0t9
private theorem n100_0_0j4 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue100_valid endpointValue101_valid endpointPass100_4
private theorem n100_0_0j10 : SpanFeatureComponent (atomOwner ⟨100,by decide⟩) 0 (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) (⟨2023,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue100_valid endpointValue101_valid endpointPass100_10
theorem atomReplay100 : Numerics.SpanFeatureBounds (atomOwner ⟨100,by decide⟩) (atomSpan ⟨100,by decide⟩) (atomLeft ⟨100,by decide⟩) (atomRight ⟨100,by decide⟩) := by
  have hs : atomSpan ⟨100,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨100,by decide⟩ = (⟨10721251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨100,by decide⟩ = (⟨2023,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n100_0_0j0
  · exact n100_0_0j1
  · exact n100_0_0j2
  · exact n100_0_0j3
  · exact n100_0_0j4
  · exact n100_0_0j5
  · exact n100_0_0j6
  · exact n100_0_0j7
  · exact n100_0_0j8
  · exact n100_0_0j9
  · exact n100_0_0j10
private theorem n101_0_0j0 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t0
private theorem n101_0_0j1 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t1
private theorem n101_0_0j2 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t2
private theorem n101_0_0j3 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t3
private theorem n101_0_0j5 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t5
private theorem n101_0_0j6 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n101_0_0v (fun _ => activeSpan0) n101_0_0t6
private theorem n101_0_0j7 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t7
private theorem n101_0_0j8 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t8
private theorem n101_0_0j9 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n101_0_0v (by simp) n101_0_0t9
private theorem n101_0_0j4 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue101_valid endpointValue102_valid endpointPass101_4
private theorem n101_0_0j10 : SpanFeatureComponent (atomOwner ⟨101,by decide⟩) 0 (⟨2023,8388608,by decide,by decide⟩ : ℚ) (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue101_valid endpointValue102_valid endpointPass101_10
theorem atomReplay101 : Numerics.SpanFeatureBounds (atomOwner ⟨101,by decide⟩) (atomSpan ⟨101,by decide⟩) (atomLeft ⟨101,by decide⟩) (atomRight ⟨101,by decide⟩) := by
  have hs : atomSpan ⟨101,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨101,by decide⟩ = (⟨2023,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨101,by decide⟩ = (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n101_0_0j0
  · exact n101_0_0j1
  · exact n101_0_0j2
  · exact n101_0_0j3
  · exact n101_0_0j4
  · exact n101_0_0j5
  · exact n101_0_0j6
  · exact n101_0_0j7
  · exact n101_0_0j8
  · exact n101_0_0j9
  · exact n101_0_0j10
private theorem n102_0_0j0 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t0
private theorem n102_0_0j1 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t1
private theorem n102_0_0j2 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t2
private theorem n102_0_0j3 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t3
private theorem n102_0_0j5 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t5
private theorem n102_0_0j6 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n102_0_0v (fun _ => activeSpan0) n102_0_0t6
private theorem n102_0_0j7 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t7
private theorem n102_0_0j8 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t8
private theorem n102_0_0j9 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n102_0_0v (by simp) n102_0_0t9
private theorem n102_0_0j4 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue102_valid endpointValue103_valid endpointPass102_4
private theorem n102_0_0j10 : SpanFeatureComponent (atomOwner ⟨102,by decide⟩) 0 (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) (⟨22139,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue102_valid endpointValue103_valid endpointPass102_10
theorem atomReplay102 : Numerics.SpanFeatureBounds (atomOwner ⟨102,by decide⟩) (atomSpan ⟨102,by decide⟩) (atomLeft ⟨102,by decide⟩) (atomRight ⟨102,by decide⟩) := by
  have hs : atomSpan ⟨102,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨102,by decide⟩ = (⟨11128841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨102,by decide⟩ = (⟨22139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n102_0_0j0
  · exact n102_0_0j1
  · exact n102_0_0j2
  · exact n102_0_0j3
  · exact n102_0_0j4
  · exact n102_0_0j5
  · exact n102_0_0j6
  · exact n102_0_0j7
  · exact n102_0_0j8
  · exact n102_0_0j9
  · exact n102_0_0j10
private theorem n103_0_0j0 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t0
private theorem n103_0_0j1 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t1
private theorem n103_0_0j2 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t2
private theorem n103_0_0j3 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t3
private theorem n103_0_0j5 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t5
private theorem n103_0_0j6 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n103_0_0v (fun _ => activeSpan0) n103_0_0t6
private theorem n103_0_0j7 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t7
private theorem n103_0_0j8 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t8
private theorem n103_0_0j9 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n103_0_0v (by simp) n103_0_0t9
private theorem n103_0_0j4 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue103_valid endpointValue104_valid endpointPass103_4
private theorem n103_0_0j10 : SpanFeatureComponent (atomOwner ⟨103,by decide⟩) 0 (⟨22139,88473600,by decide,by decide⟩ : ℚ) (⟨17101,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue103_valid endpointValue104_valid endpointPass103_10
theorem atomReplay103 : Numerics.SpanFeatureBounds (atomOwner ⟨103,by decide⟩) (atomSpan ⟨103,by decide⟩) (atomLeft ⟨103,by decide⟩) (atomRight ⟨103,by decide⟩) := by
  have hs : atomSpan ⟨103,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨103,by decide⟩ = (⟨22139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨103,by decide⟩ = (⟨17101,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n103_0_0j0
  · exact n103_0_0j1
  · exact n103_0_0j2
  · exact n103_0_0j3
  · exact n103_0_0j4
  · exact n103_0_0j5
  · exact n103_0_0j6
  · exact n103_0_0j7
  · exact n103_0_0j8
  · exact n103_0_0j9
  · exact n103_0_0j10
private theorem n104_0_0j0 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t0
private theorem n104_0_0j1 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t1
private theorem n104_0_0j2 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t2
private theorem n104_0_0j3 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t3
private theorem n104_0_0j5 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t5
private theorem n104_0_0j6 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n104_0_0v (fun _ => activeSpan0) n104_0_0t6
private theorem n104_0_0j7 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t7
private theorem n104_0_0j8 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t8
private theorem n104_0_0j9 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n104_0_0v (by simp) n104_0_0t9
private theorem n104_0_0j4 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue104_valid endpointValue105_valid endpointPass104_4
private theorem n104_0_0j10 : SpanFeatureComponent (atomOwner ⟨104,by decide⟩) 0 (⟨17101,67108864,by decide,by decide⟩ : ℚ) (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue104_valid endpointValue105_valid endpointPass104_10
theorem atomReplay104 : Numerics.SpanFeatureBounds (atomOwner ⟨104,by decide⟩) (atomSpan ⟨104,by decide⟩) (atomLeft ⟨104,by decide⟩) (atomRight ⟨104,by decide⟩) := by
  have hs : atomSpan ⟨104,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨104,by decide⟩ = (⟨17101,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨104,by decide⟩ = (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n104_0_0j0
  · exact n104_0_0j1
  · exact n104_0_0j2
  · exact n104_0_0j3
  · exact n104_0_0j4
  · exact n104_0_0j5
  · exact n104_0_0j6
  · exact n104_0_0j7
  · exact n104_0_0j8
  · exact n104_0_0j9
  · exact n104_0_0j10
private theorem n105_0_0j0 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t0
private theorem n105_0_0j1 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t1
private theorem n105_0_0j2 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t2
private theorem n105_0_0j3 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t3
private theorem n105_0_0j5 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t5
private theorem n105_0_0j6 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n105_0_0v (fun _ => activeSpan0) n105_0_0t6
private theorem n105_0_0j7 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t7
private theorem n105_0_0j8 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t8
private theorem n105_0_0j9 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n105_0_0v (by simp) n105_0_0t9
private theorem n105_0_0j4 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue105_valid endpointValue106_valid endpointPass105_4
private theorem n105_0_0j10 : SpanFeatureComponent (atomOwner ⟨105,by decide⟩) 0 (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue105_valid endpointValue106_valid endpointPass105_10
theorem atomReplay105 : Numerics.SpanFeatureBounds (atomOwner ⟨105,by decide⟩) (atomSpan ⟨105,by decide⟩) (atomLeft ⟨105,by decide⟩) (atomRight ⟨105,by decide⟩) := by
  have hs : atomSpan ⟨105,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨105,by decide⟩ = (⟨1469107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨105,by decide⟩ = (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n105_0_0j0
  · exact n105_0_0j1
  · exact n105_0_0j2
  · exact n105_0_0j3
  · exact n105_0_0j4
  · exact n105_0_0j5
  · exact n105_0_0j6
  · exact n105_0_0j7
  · exact n105_0_0j8
  · exact n105_0_0j9
  · exact n105_0_0j10
private theorem n106_0_0j0 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t0
private theorem n106_0_0j1 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t1
private theorem n106_0_0j2 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t2
private theorem n106_0_0j3 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t3
private theorem n106_0_0j5 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t5
private theorem n106_0_0j6 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n106_0_0v (fun _ => activeSpan0) n106_0_0t6
private theorem n106_0_0j7 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t7
private theorem n106_0_0j8 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t8
private theorem n106_0_0j9 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n106_0_0v (by simp) n106_0_0t9
private theorem n106_0_0j4 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue106_valid endpointValue107_valid endpointPass106_4
private theorem n106_0_0j10 : SpanFeatureComponent (atomOwner ⟨106,by decide⟩) 0 (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) (⟨7047,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue106_valid endpointValue107_valid endpointPass106_10
theorem atomReplay106 : Numerics.SpanFeatureBounds (atomOwner ⟨106,by decide⟩) (atomSpan ⟨106,by decide⟩) (atomLeft ⟨106,by decide⟩) (atomRight ⟨106,by decide⟩) := by
  have hs : atomSpan ⟨106,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨106,by decide⟩ = (⟨2392841,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨106,by decide⟩ = (⟨7047,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n106_0_0j0
  · exact n106_0_0j1
  · exact n106_0_0j2
  · exact n106_0_0j3
  · exact n106_0_0j4
  · exact n106_0_0j5
  · exact n106_0_0j6
  · exact n106_0_0j7
  · exact n106_0_0j8
  · exact n106_0_0j9
  · exact n106_0_0j10
private theorem n107_0_0j0 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t0
private theorem n107_0_0j1 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t1
private theorem n107_0_0j2 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t2
private theorem n107_0_0j3 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t3
private theorem n107_0_0j5 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t5
private theorem n107_0_0j6 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n107_0_0v (fun _ => activeSpan0) n107_0_0t6
private theorem n107_0_0j7 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t7
private theorem n107_0_0j8 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t8
private theorem n107_0_0j9 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n107_0_0v (by simp) n107_0_0t9
private theorem n107_0_0j4 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue107_valid endpointValue108_valid endpointPass107_4
private theorem n107_0_0j10 : SpanFeatureComponent (atomOwner ⟨107,by decide⟩) 0 (⟨7047,26214400,by decide,by decide⟩ : ℚ) (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue107_valid endpointValue108_valid endpointPass107_10
theorem atomReplay107 : Numerics.SpanFeatureBounds (atomOwner ⟨107,by decide⟩) (atomSpan ⟨107,by decide⟩) (atomLeft ⟨107,by decide⟩) (atomRight ⟨107,by decide⟩) := by
  have hs : atomSpan ⟨107,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨107,by decide⟩ = (⟨7047,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨107,by decide⟩ = (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n107_0_0j0
  · exact n107_0_0j1
  · exact n107_0_0j2
  · exact n107_0_0j3
  · exact n107_0_0j4
  · exact n107_0_0j5
  · exact n107_0_0j6
  · exact n107_0_0j7
  · exact n107_0_0j8
  · exact n107_0_0j9
  · exact n107_0_0j10
private theorem n108_0_0j0 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t0
private theorem n108_0_0j1 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t1
private theorem n108_0_0j2 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t2
private theorem n108_0_0j3 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t3
private theorem n108_0_0j5 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t5
private theorem n108_0_0j6 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n108_0_0v (fun _ => activeSpan0) n108_0_0t6
private theorem n108_0_0j7 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t7
private theorem n108_0_0j8 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t8
private theorem n108_0_0j9 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n108_0_0v (by simp) n108_0_0t9
private theorem n108_0_0j4 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue108_valid endpointValue109_valid endpointPass108_4
private theorem n108_0_0j10 : SpanFeatureComponent (atomOwner ⟨108,by decide⟩) 0 (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) (⟨63041,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue108_valid endpointValue109_valid endpointPass108_10
theorem atomReplay108 : Numerics.SpanFeatureBounds (atomOwner ⟨108,by decide⟩) (atomSpan ⟨108,by decide⟩) (atomLeft ⟨108,by decide⟩) (atomRight ⟨108,by decide⟩) := by
  have hs : atomSpan ⟨108,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨108,by decide⟩ = (⟨12391883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨108,by decide⟩ = (⟨63041,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n108_0_0j0
  · exact n108_0_0j1
  · exact n108_0_0j2
  · exact n108_0_0j3
  · exact n108_0_0j4
  · exact n108_0_0j5
  · exact n108_0_0j6
  · exact n108_0_0j7
  · exact n108_0_0j8
  · exact n108_0_0j9
  · exact n108_0_0j10
private theorem n109_0_0j0 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t0
private theorem n109_0_0j1 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t1
private theorem n109_0_0j2 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t2
private theorem n109_0_0j3 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t3
private theorem n109_0_0j5 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t5
private theorem n109_0_0j6 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n109_0_0v (fun _ => activeSpan0) n109_0_0t6
private theorem n109_0_0j7 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t7
private theorem n109_0_0j8 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t8
private theorem n109_0_0j9 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n109_0_0v (by simp) n109_0_0t9
private theorem n109_0_0j4 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue109_valid endpointValue110_valid endpointPass109_4
private theorem n109_0_0j10 : SpanFeatureComponent (atomOwner ⟨109,by decide⟩) 0 (⟨63041,226492416,by decide,by decide⟩ : ℚ) (⟨475043,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue109_valid endpointValue110_valid endpointPass109_10
theorem atomReplay109 : Numerics.SpanFeatureBounds (atomOwner ⟨109,by decide⟩) (atomSpan ⟨109,by decide⟩) (atomLeft ⟨109,by decide⟩) (atomRight ⟨109,by decide⟩) := by
  have hs : atomSpan ⟨109,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨109,by decide⟩ = (⟨63041,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨109,by decide⟩ = (⟨475043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n109_0_0j0
  · exact n109_0_0j1
  · exact n109_0_0j2
  · exact n109_0_0j3
  · exact n109_0_0j4
  · exact n109_0_0j5
  · exact n109_0_0j6
  · exact n109_0_0j7
  · exact n109_0_0j8
  · exact n109_0_0j9
  · exact n109_0_0j10
private theorem n110_0_0j0 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t0
private theorem n110_0_0j1 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t1
private theorem n110_0_0j2 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t2
private theorem n110_0_0j3 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t3
private theorem n110_0_0j5 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t5
private theorem n110_0_0j6 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n110_0_0v (fun _ => activeSpan0) n110_0_0t6
private theorem n110_0_0j7 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t7
private theorem n110_0_0j8 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t8
private theorem n110_0_0j9 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n110_0_0v (by simp) n110_0_0t9
private theorem n110_0_0j4 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue110_valid endpointValue111_valid endpointPass110_4
private theorem n110_0_0j10 : SpanFeatureComponent (atomOwner ⟨110,by decide⟩) 0 (⟨475043,1677721600,by decide,by decide⟩ : ℚ) (⟨637,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue110_valid endpointValue111_valid endpointPass110_10
theorem atomReplay110 : Numerics.SpanFeatureBounds (atomOwner ⟨110,by decide⟩) (atomSpan ⟨110,by decide⟩) (atomLeft ⟨110,by decide⟩) (atomRight ⟨110,by decide⟩) := by
  have hs : atomSpan ⟨110,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨110,by decide⟩ = (⟨475043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨110,by decide⟩ = (⟨637,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n110_0_0j0
  · exact n110_0_0j1
  · exact n110_0_0j2
  · exact n110_0_0j3
  · exact n110_0_0j4
  · exact n110_0_0j5
  · exact n110_0_0j6
  · exact n110_0_0j7
  · exact n110_0_0j8
  · exact n110_0_0j9
  · exact n110_0_0j10
private theorem n111_0_0j0 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t0
private theorem n111_0_0j1 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t1
private theorem n111_0_0j2 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t2
private theorem n111_0_0j3 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t3
private theorem n111_0_0j5 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t5
private theorem n111_0_0j6 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n111_0_0v (fun _ => activeSpan0) n111_0_0t6
private theorem n111_0_0j7 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t7
private theorem n111_0_0j8 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t8
private theorem n111_0_0j9 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n111_0_0v (by simp) n111_0_0t9
private theorem n111_0_0j4 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue111_valid endpointValue112_valid endpointPass111_4
private theorem n111_0_0j10 : SpanFeatureComponent (atomOwner ⟨111,by decide⟩) 0 (⟨637,2211840,by decide,by decide⟩ : ℚ) (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue111_valid endpointValue112_valid endpointPass111_10
theorem atomReplay111 : Numerics.SpanFeatureBounds (atomOwner ⟨111,by decide⟩) (atomSpan ⟨111,by decide⟩) (atomLeft ⟨111,by decide⟩) (atomRight ⟨111,by decide⟩) := by
  have hs : atomSpan ⟨111,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨111,by decide⟩ = (⟨637,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨111,by decide⟩ = (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n111_0_0j0
  · exact n111_0_0j1
  · exact n111_0_0j2
  · exact n111_0_0j3
  · exact n111_0_0j4
  · exact n111_0_0j5
  · exact n111_0_0j6
  · exact n111_0_0j7
  · exact n111_0_0j8
  · exact n111_0_0j9
  · exact n111_0_0j10
private theorem n112_0_0j0 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t0
private theorem n112_0_0j1 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t1
private theorem n112_0_0j2 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t2
private theorem n112_0_0j3 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t3
private theorem n112_0_0j5 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t5
private theorem n112_0_0j6 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n112_0_0v (fun _ => activeSpan0) n112_0_0t6
private theorem n112_0_0j7 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t7
private theorem n112_0_0j8 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t8
private theorem n112_0_0j9 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n112_0_0v (by simp) n112_0_0t9
private theorem n112_0_0j4 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue112_valid endpointValue113_valid endpointPass112_4
private theorem n112_0_0j10 : SpanFeatureComponent (atomOwner ⟨112,by decide⟩) 0 (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) (⟨62453,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue112_valid endpointValue113_valid endpointPass112_10
theorem atomReplay112 : Numerics.SpanFeatureBounds (atomOwner ⟨112,by decide⟩) (atomSpan ⟨112,by decide⟩) (atomLeft ⟨112,by decide⟩) (atomRight ⟨112,by decide⟩) := by
  have hs : atomSpan ⟨112,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨112,by decide⟩ = (⟨13266991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨112,by decide⟩ = (⟨62453,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n112_0_0j0
  · exact n112_0_0j1
  · exact n112_0_0j2
  · exact n112_0_0j3
  · exact n112_0_0j4
  · exact n112_0_0j5
  · exact n112_0_0j6
  · exact n112_0_0j7
  · exact n112_0_0j8
  · exact n112_0_0j9
  · exact n112_0_0j10
private theorem n113_0_0j0 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t0
private theorem n113_0_0j1 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t1
private theorem n113_0_0j2 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t2
private theorem n113_0_0j3 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t3
private theorem n113_0_0j5 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t5
private theorem n113_0_0j6 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n113_0_0v (fun _ => activeSpan0) n113_0_0t6
private theorem n113_0_0j7 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t7
private theorem n113_0_0j8 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t8
private theorem n113_0_0j9 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n113_0_0v (by simp) n113_0_0t9
private theorem n113_0_0j4 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue113_valid endpointValue114_valid endpointPass113_4
private theorem n113_0_0j10 : SpanFeatureComponent (atomOwner ⟨113,by decide⟩) 0 (⟨62453,209715200,by decide,by decide⟩ : ℚ) (⟨548573,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue113_valid endpointValue114_valid endpointPass113_10
theorem atomReplay113 : Numerics.SpanFeatureBounds (atomOwner ⟨113,by decide⟩) (atomSpan ⟨113,by decide⟩) (atomLeft ⟨113,by decide⟩) (atomRight ⟨113,by decide⟩) := by
  have hs : atomSpan ⟨113,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨113,by decide⟩ = (⟨62453,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨113,by decide⟩ = (⟨548573,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n113_0_0j0
  · exact n113_0_0j1
  · exact n113_0_0j2
  · exact n113_0_0j3
  · exact n113_0_0j4
  · exact n113_0_0j5
  · exact n113_0_0j6
  · exact n113_0_0j7
  · exact n113_0_0j8
  · exact n113_0_0j9
  · exact n113_0_0j10
private theorem n114_0_0j0 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t0
private theorem n114_0_0j1 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t1
private theorem n114_0_0j2 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t2
private theorem n114_0_0j3 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t3
private theorem n114_0_0j5 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t5
private theorem n114_0_0j6 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n114_0_0v (fun _ => activeSpan0) n114_0_0t6
private theorem n114_0_0j7 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t7
private theorem n114_0_0j8 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t8
private theorem n114_0_0j9 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n114_0_0v (by simp) n114_0_0t9
private theorem n114_0_0j4 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue114_valid endpointValue115_valid endpointPass114_4
private theorem n114_0_0j10 : SpanFeatureComponent (atomOwner ⟨114,by decide⟩) 0 (⟨548573,1811939328,by decide,by decide⟩ : ℚ) (⟨217819,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue114_valid endpointValue115_valid endpointPass114_10
theorem atomReplay114 : Numerics.SpanFeatureBounds (atomOwner ⟨114,by decide⟩) (atomSpan ⟨114,by decide⟩) (atomLeft ⟨114,by decide⟩) (atomRight ⟨114,by decide⟩) := by
  have hs : atomSpan ⟨114,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨114,by decide⟩ = (⟨548573,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨114,by decide⟩ = (⟨217819,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n114_0_0j0
  · exact n114_0_0j1
  · exact n114_0_0j2
  · exact n114_0_0j3
  · exact n114_0_0j4
  · exact n114_0_0j5
  · exact n114_0_0j6
  · exact n114_0_0j7
  · exact n114_0_0j8
  · exact n114_0_0j9
  · exact n114_0_0j10
private theorem n115_0_0j0 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t0
private theorem n115_0_0j1 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t1
private theorem n115_0_0j2 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t2
private theorem n115_0_0j3 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t3
private theorem n115_0_0j4 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t4
private theorem n115_0_0j5 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t5
private theorem n115_0_0j6 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n115_0_0v (fun _ => activeSpan0) n115_0_0t6
private theorem n115_0_0j7 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t7
private theorem n115_0_0j8 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t8
private theorem n115_0_0j9 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t9
private theorem n115_0_0j10 : SpanFeatureComponent (atomOwner ⟨115,by decide⟩) 0 (⟨217819,707788800,by decide,by decide⟩ : ℚ) (⟨104949,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n115_0_0v (by simp) n115_0_0t10
theorem atomReplay115 : Numerics.SpanFeatureBounds (atomOwner ⟨115,by decide⟩) (atomSpan ⟨115,by decide⟩) (atomLeft ⟨115,by decide⟩) (atomRight ⟨115,by decide⟩) := by
  have hs : atomSpan ⟨115,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨115,by decide⟩ = (⟨217819,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨115,by decide⟩ = (⟨104949,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n115_0_0j0
  · exact n115_0_0j1
  · exact n115_0_0j2
  · exact n115_0_0j3
  · exact n115_0_0j4
  · exact n115_0_0j5
  · exact n115_0_0j6
  · exact n115_0_0j7
  · exact n115_0_0j8
  · exact n115_0_0j9
  · exact n115_0_0j10
private theorem n116_0_0j0 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t0
private theorem n116_0_0j1 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t1
private theorem n116_0_0j2 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t2
private theorem n116_0_0j3 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t3
private theorem n116_0_0j5 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t5
private theorem n116_0_0j6 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n116_0_0v (fun _ => activeSpan0) n116_0_0t6
private theorem n116_0_0j7 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t7
private theorem n116_0_0j8 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t8
private theorem n116_0_0j9 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n116_0_0v (by simp) n116_0_0t9
private theorem n116_0_0j4 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue116_valid endpointValue117_valid endpointPass116_4
private theorem n116_0_0j10 : SpanFeatureComponent (atomOwner ⟨116,by decide⟩) 0 (⟨104949,335544320,by decide,by decide⟩ : ℚ) (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue116_valid endpointValue117_valid endpointPass116_10
theorem atomReplay116 : Numerics.SpanFeatureBounds (atomOwner ⟨116,by decide⟩) (atomSpan ⟨116,by decide⟩) (atomLeft ⟨116,by decide⟩) (atomRight ⟨116,by decide⟩) := by
  have hs : atomSpan ⟨116,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨116,by decide⟩ = (⟨104949,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨116,by decide⟩ = (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n116_0_0j0
  · exact n116_0_0j1
  · exact n116_0_0j2
  · exact n116_0_0j3
  · exact n116_0_0j4
  · exact n116_0_0j5
  · exact n116_0_0j6
  · exact n116_0_0j7
  · exact n116_0_0j8
  · exact n116_0_0j9
  · exact n116_0_0j10
private theorem n117_0_0j0 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t0
private theorem n117_0_0j1 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t1
private theorem n117_0_0j2 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t2
private theorem n117_0_0j3 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t3
private theorem n117_0_0j5 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t5
private theorem n117_0_0j6 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n117_0_0v (fun _ => activeSpan0) n117_0_0t6
private theorem n117_0_0j7 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t7
private theorem n117_0_0j8 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t8
private theorem n117_0_0j9 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n117_0_0v (by simp) n117_0_0t9
private theorem n117_0_0j4 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue117_valid endpointValue118_valid endpointPass117_4
private theorem n117_0_0j10 : SpanFeatureComponent (atomOwner ⟨117,by decide⟩) 0 (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue117_valid endpointValue118_valid endpointPass117_10
theorem atomReplay117 : Numerics.SpanFeatureBounds (atomOwner ⟨117,by decide⟩) (atomSpan ⟨117,by decide⟩) (atomLeft ⟨117,by decide⟩) (atomRight ⟨117,by decide⟩) := by
  have hs : atomSpan ⟨117,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨117,by decide⟩ = (⟨1799677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨117,by decide⟩ = (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n117_0_0j0
  · exact n117_0_0j1
  · exact n117_0_0j2
  · exact n117_0_0j3
  · exact n117_0_0j4
  · exact n117_0_0j5
  · exact n117_0_0j6
  · exact n117_0_0j7
  · exact n117_0_0j8
  · exact n117_0_0j9
  · exact n117_0_0j10
private theorem n118_0_0j0 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t0
private theorem n118_0_0j1 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t1
private theorem n118_0_0j2 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t2
private theorem n118_0_0j3 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t3
private theorem n118_0_0j5 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t5
private theorem n118_0_0j6 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n118_0_0v (fun _ => activeSpan0) n118_0_0t6
private theorem n118_0_0j7 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t7
private theorem n118_0_0j8 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t8
private theorem n118_0_0j9 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n118_0_0v (by simp) n118_0_0t9
private theorem n118_0_0j4 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue118_valid endpointValue119_valid endpointPass118_4
private theorem n118_0_0j10 : SpanFeatureComponent (atomOwner ⟨118,by decide⟩) 0 (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) (⟨43,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue118_valid endpointValue119_valid endpointPass118_10
theorem atomReplay118 : Numerics.SpanFeatureBounds (atomOwner ⟨118,by decide⟩) (atomSpan ⟨118,by decide⟩) (atomLeft ⟨118,by decide⟩) (atomRight ⟨118,by decide⟩) := by
  have hs : atomSpan ⟨118,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨118,by decide⟩ = (⟨14628313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨118,by decide⟩ = (⟨43,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n118_0_0j0
  · exact n118_0_0j1
  · exact n118_0_0j2
  · exact n118_0_0j3
  · exact n118_0_0j4
  · exact n118_0_0j5
  · exact n118_0_0j6
  · exact n118_0_0j7
  · exact n118_0_0j8
  · exact n118_0_0j9
  · exact n118_0_0j10
private theorem n119_0_0j0 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t0
private theorem n119_0_0j1 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t1
private theorem n119_0_0j2 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t2
private theorem n119_0_0j3 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t3
private theorem n119_0_0j5 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t5
private theorem n119_0_0j6 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n119_0_0v (fun _ => activeSpan0) n119_0_0t6
private theorem n119_0_0j7 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t7
private theorem n119_0_0j8 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t8
private theorem n119_0_0j9 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n119_0_0v (by simp) n119_0_0t9
private theorem n119_0_0j4 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue119_valid endpointValue120_valid endpointPass119_4
private theorem n119_0_0j10 : SpanFeatureComponent (atomOwner ⟨119,by decide⟩) 0 (⟨43,131072,by decide,by decide⟩ : ℚ) (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue119_valid endpointValue120_valid endpointPass119_10
theorem atomReplay119 : Numerics.SpanFeatureBounds (atomOwner ⟨119,by decide⟩) (atomSpan ⟨119,by decide⟩) (atomLeft ⟨119,by decide⟩) (atomRight ⟨119,by decide⟩) := by
  have hs : atomSpan ⟨119,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨119,by decide⟩ = (⟨43,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨119,by decide⟩ = (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n119_0_0j0
  · exact n119_0_0j1
  · exact n119_0_0j2
  · exact n119_0_0j3
  · exact n119_0_0j4
  · exact n119_0_0j5
  · exact n119_0_0j6
  · exact n119_0_0j7
  · exact n119_0_0j8
  · exact n119_0_0j9
  · exact n119_0_0j10
private theorem n120_0_0j0 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t0
private theorem n120_0_0j1 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t1
private theorem n120_0_0j2 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t2
private theorem n120_0_0j3 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t3
private theorem n120_0_0j5 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t5
private theorem n120_0_0j6 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n120_0_0v (fun _ => activeSpan0) n120_0_0t6
private theorem n120_0_0j7 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t7
private theorem n120_0_0j8 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t8
private theorem n120_0_0j9 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n120_0_0v (by simp) n120_0_0t9
private theorem n120_0_0j4 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue120_valid endpointValue121_valid endpointPass120_4
private theorem n120_0_0j10 : SpanFeatureComponent (atomOwner ⟨120,by decide⟩) 0 (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) (⟨383263,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue120_valid endpointValue121_valid endpointPass120_10
theorem atomReplay120 : Numerics.SpanFeatureBounds (atomOwner ⟨120,by decide⟩) (atomSpan ⟨120,by decide⟩) (atomLeft ⟨120,by decide⟩) (atomRight ⟨120,by decide⟩) := by
  have hs : atomSpan ⟨120,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨120,by decide⟩ = (⟨15094871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨120,by decide⟩ = (⟨383263,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n120_0_0j0
  · exact n120_0_0j1
  · exact n120_0_0j2
  · exact n120_0_0j3
  · exact n120_0_0j4
  · exact n120_0_0j5
  · exact n120_0_0j6
  · exact n120_0_0j7
  · exact n120_0_0j8
  · exact n120_0_0j9
  · exact n120_0_0j10
private theorem n121_0_0j0 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t0
private theorem n121_0_0j1 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t1
private theorem n121_0_0j2 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t2
private theorem n121_0_0j3 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t3
private theorem n121_0_0j5 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t5
private theorem n121_0_0j6 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n121_0_0v (fun _ => activeSpan0) n121_0_0t6
private theorem n121_0_0j7 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t7
private theorem n121_0_0j8 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t8
private theorem n121_0_0j9 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n121_0_0v (by simp) n121_0_0t9
private theorem n121_0_0j4 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue121_valid endpointValue122_valid endpointPass121_4
private theorem n121_0_0j10 : SpanFeatureComponent (atomOwner ⟨121,by decide⟩) 0 (⟨383263,1132462080,by decide,by decide⟩ : ℚ) (⟨576583,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue121_valid endpointValue122_valid endpointPass121_10
theorem atomReplay121 : Numerics.SpanFeatureBounds (atomOwner ⟨121,by decide⟩) (atomSpan ⟨121,by decide⟩) (atomLeft ⟨121,by decide⟩) (atomRight ⟨121,by decide⟩) := by
  have hs : atomSpan ⟨121,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨121,by decide⟩ = (⟨383263,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨121,by decide⟩ = (⟨576583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n121_0_0j0
  · exact n121_0_0j1
  · exact n121_0_0j2
  · exact n121_0_0j3
  · exact n121_0_0j4
  · exact n121_0_0j5
  · exact n121_0_0j6
  · exact n121_0_0j7
  · exact n121_0_0j8
  · exact n121_0_0j9
  · exact n121_0_0j10
private theorem n122_0_0j0 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t0
private theorem n122_0_0j1 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t1
private theorem n122_0_0j2 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t2
private theorem n122_0_0j3 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t3
private theorem n122_0_0j5 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t5
private theorem n122_0_0j6 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n122_0_0v (fun _ => activeSpan0) n122_0_0t6
private theorem n122_0_0j7 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t7
private theorem n122_0_0j8 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t8
private theorem n122_0_0j9 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n122_0_0v (by simp) n122_0_0t9
private theorem n122_0_0j4 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue122_valid endpointValue123_valid endpointPass122_4
private theorem n122_0_0j10 : SpanFeatureComponent (atomOwner ⟨122,by decide⟩) 0 (⟨576583,1677721600,by decide,by decide⟩ : ℚ) (⟨246977,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue122_valid endpointValue123_valid endpointPass122_10
theorem atomReplay122 : Numerics.SpanFeatureBounds (atomOwner ⟨122,by decide⟩) (atomSpan ⟨122,by decide⟩) (atomLeft ⟨122,by decide⟩) (atomRight ⟨122,by decide⟩) := by
  have hs : atomSpan ⟨122,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨122,by decide⟩ = (⟨576583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨122,by decide⟩ = (⟨246977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n122_0_0j0
  · exact n122_0_0j1
  · exact n122_0_0j2
  · exact n122_0_0j3
  · exact n122_0_0j4
  · exact n122_0_0j5
  · exact n122_0_0j6
  · exact n122_0_0j7
  · exact n122_0_0j8
  · exact n122_0_0j9
  · exact n122_0_0j10
private theorem n123_0_0j0 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t0
private theorem n123_0_0j1 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t1
private theorem n123_0_0j2 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t2
private theorem n123_0_0j3 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t3
private theorem n123_0_0j5 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t5
private theorem n123_0_0j6 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n123_0_0v (fun _ => activeSpan0) n123_0_0t6
private theorem n123_0_0j7 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t7
private theorem n123_0_0j8 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t8
private theorem n123_0_0j9 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n123_0_0v (by simp) n123_0_0t9
private theorem n123_0_0j4 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue123_valid endpointValue124_valid endpointPass123_4
private theorem n123_0_0j10 : SpanFeatureComponent (atomOwner ⟨123,by decide⟩) 0 (⟨246977,707788800,by decide,by decide⟩ : ℚ) (⟨641875,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue123_valid endpointValue124_valid endpointPass123_10
theorem atomReplay123 : Numerics.SpanFeatureBounds (atomOwner ⟨123,by decide⟩) (atomSpan ⟨123,by decide⟩) (atomLeft ⟨123,by decide⟩) (atomRight ⟨123,by decide⟩) := by
  have hs : atomSpan ⟨123,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨123,by decide⟩ = (⟨246977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨123,by decide⟩ = (⟨641875,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n123_0_0j0
  · exact n123_0_0j1
  · exact n123_0_0j2
  · exact n123_0_0j3
  · exact n123_0_0j4
  · exact n123_0_0j5
  · exact n123_0_0j6
  · exact n123_0_0j7
  · exact n123_0_0j8
  · exact n123_0_0j9
  · exact n123_0_0j10
private theorem n124_0_0j0 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t0
private theorem n124_0_0j1 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t1
private theorem n124_0_0j2 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t2
private theorem n124_0_0j3 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t3
private theorem n124_0_0j5 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t5
private theorem n124_0_0j6 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n124_0_0v (fun _ => activeSpan0) n124_0_0t6
private theorem n124_0_0j7 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t7
private theorem n124_0_0j8 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t8
private theorem n124_0_0j9 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n124_0_0v (by simp) n124_0_0t9
private theorem n124_0_0j4 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue124_valid endpointValue125_valid endpointPass124_4
private theorem n124_0_0j10 : SpanFeatureComponent (atomOwner ⟨124,by decide⟩) 0 (⟨641875,1811939328,by decide,by decide⟩ : ℚ) (⟨75411,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue124_valid endpointValue125_valid endpointPass124_10
theorem atomReplay124 : Numerics.SpanFeatureBounds (atomOwner ⟨124,by decide⟩) (atomSpan ⟨124,by decide⟩) (atomLeft ⟨124,by decide⟩) (atomRight ⟨124,by decide⟩) := by
  have hs : atomSpan ⟨124,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨124,by decide⟩ = (⟨641875,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨124,by decide⟩ = (⟨75411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n124_0_0j0
  · exact n124_0_0j1
  · exact n124_0_0j2
  · exact n124_0_0j3
  · exact n124_0_0j4
  · exact n124_0_0j5
  · exact n124_0_0j6
  · exact n124_0_0j7
  · exact n124_0_0j8
  · exact n124_0_0j9
  · exact n124_0_0j10
private theorem n125_0_0j0 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t0
private theorem n125_0_0j1 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t1
private theorem n125_0_0j2 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t2
private theorem n125_0_0j3 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t3
private theorem n125_0_0j5 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t5
private theorem n125_0_0j6 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n125_0_0v (fun _ => activeSpan0) n125_0_0t6
private theorem n125_0_0j7 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t7
private theorem n125_0_0j8 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t8
private theorem n125_0_0j9 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n125_0_0v (by simp) n125_0_0t9
private theorem n125_0_0j4 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue125_valid endpointValue126_valid endpointPass125_4
private theorem n125_0_0j10 : SpanFeatureComponent (atomOwner ⟨125,by decide⟩) 0 (⟨75411,209715200,by decide,by decide⟩ : ℚ) (⟨661289,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue125_valid endpointValue126_valid endpointPass125_10
theorem atomReplay125 : Numerics.SpanFeatureBounds (atomOwner ⟨125,by decide⟩) (atomSpan ⟨125,by decide⟩) (atomLeft ⟨125,by decide⟩) (atomRight ⟨125,by decide⟩) := by
  have hs : atomSpan ⟨125,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨125,by decide⟩ = (⟨75411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨125,by decide⟩ = (⟨661289,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n125_0_0j0
  · exact n125_0_0j1
  · exact n125_0_0j2
  · exact n125_0_0j3
  · exact n125_0_0j4
  · exact n125_0_0j5
  · exact n125_0_0j6
  · exact n125_0_0j7
  · exact n125_0_0j8
  · exact n125_0_0j9
  · exact n125_0_0j10
private theorem n126_0_0j0 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t0
private theorem n126_0_0j1 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t1
private theorem n126_0_0j2 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t2
private theorem n126_0_0j3 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t3
private theorem n126_0_0j5 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t5
private theorem n126_0_0j6 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n126_0_0v (fun _ => activeSpan0) n126_0_0t6
private theorem n126_0_0j7 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t7
private theorem n126_0_0j8 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t8
private theorem n126_0_0j9 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n126_0_0v (by simp) n126_0_0t9
private theorem n126_0_0j4 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue126_valid endpointValue127_valid endpointPass126_4
private theorem n126_0_0j10 : SpanFeatureComponent (atomOwner ⟨126,by decide⟩) 0 (⟨661289,1811939328,by decide,by decide⟩ : ℚ) (⟨1,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue126_valid endpointValue127_valid endpointPass126_10
theorem atomReplay126 : Numerics.SpanFeatureBounds (atomOwner ⟨126,by decide⟩) (atomSpan ⟨126,by decide⟩) (atomLeft ⟨126,by decide⟩) (atomRight ⟨126,by decide⟩) := by
  have hs : atomSpan ⟨126,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨126,by decide⟩ = (⟨661289,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨126,by decide⟩ = (⟨1,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n126_0_0j0
  · exact n126_0_0j1
  · exact n126_0_0j2
  · exact n126_0_0j3
  · exact n126_0_0j4
  · exact n126_0_0j5
  · exact n126_0_0j6
  · exact n126_0_0j7
  · exact n126_0_0j8
  · exact n126_0_0j9
  · exact n126_0_0j10
private theorem n127_0_0j0 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t0
private theorem n127_0_0j1 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t1
private theorem n127_0_0j2 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t2
private theorem n127_0_0j3 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t3
private theorem n127_0_0j5 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t5
private theorem n127_0_0j6 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n127_0_0v (fun _ => activeSpan0) n127_0_0t6
private theorem n127_0_0j7 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t7
private theorem n127_0_0j8 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t8
private theorem n127_0_0j9 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n127_0_0v (by simp) n127_0_0t9
private theorem n127_0_0j4 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue127_valid endpointValue128_valid endpointPass127_4
private theorem n127_0_0j10 : SpanFeatureComponent (atomOwner ⟨127,by decide⟩) 0 (⟨1,2700,by decide,by decide⟩ : ℚ) (⟨630509,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue127_valid endpointValue128_valid endpointPass127_10
theorem atomReplay127 : Numerics.SpanFeatureBounds (atomOwner ⟨127,by decide⟩) (atomSpan ⟨127,by decide⟩) (atomLeft ⟨127,by decide⟩) (atomRight ⟨127,by decide⟩) := by
  have hs : atomSpan ⟨127,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨127,by decide⟩ = (⟨1,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨127,by decide⟩ = (⟨630509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n127_0_0j0
  · exact n127_0_0j1
  · exact n127_0_0j2
  · exact n127_0_0j3
  · exact n127_0_0j4
  · exact n127_0_0j5
  · exact n127_0_0j6
  · exact n127_0_0j7
  · exact n127_0_0j8
  · exact n127_0_0j9
  · exact n127_0_0j10

theorem replayPart3 : CoversIndices AtomReplayed 96 128 := by
  refine coversIndices_of_fin (P := AtomReplayed) 96 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay96
  · intro h
    exact atomReplay97
  · intro h
    exact atomReplay98
  · intro h
    exact atomReplay99
  · intro h
    exact atomReplay100
  · intro h
    exact atomReplay101
  · intro h
    exact atomReplay102
  · intro h
    exact atomReplay103
  · intro h
    exact atomReplay104
  · intro h
    exact atomReplay105
  · intro h
    exact atomReplay106
  · intro h
    exact atomReplay107
  · intro h
    exact atomReplay108
  · intro h
    exact atomReplay109
  · intro h
    exact atomReplay110
  · intro h
    exact atomReplay111
  · intro h
    exact atomReplay112
  · intro h
    exact atomReplay113
  · intro h
    exact atomReplay114
  · intro h
    exact atomReplay115
  · intro h
    exact atomReplay116
  · intro h
    exact atomReplay117
  · intro h
    exact atomReplay118
  · intro h
    exact atomReplay119
  · intro h
    exact atomReplay120
  · intro h
    exact atomReplay121
  · intro h
    exact atomReplay122
  · intro h
    exact atomReplay123
  · intro h
    exact atomReplay124
  · intro h
    exact atomReplay125
  · intro h
    exact atomReplay126
  · intro h
    exact atomReplay127
end Frankl.CertificateFeature
