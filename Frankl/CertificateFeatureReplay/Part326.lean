import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part326
import Frankl.CertificateFeatureReplay.Part324
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10432_0_0j0 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t0
private theorem n10432_0_0j1 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t1
private theorem n10432_0_0j2 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t2
private theorem n10432_0_0j3 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t3
private theorem n10432_0_0j5 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t5
private theorem n10432_0_0j6 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10432_0_0v (fun _ => activeSpan137) n10432_0_0t6
private theorem n10432_0_0j7 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t7
private theorem n10432_0_0j8 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t8
private theorem n10432_0_0j9 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10432_0_0v (by simp) n10432_0_0t9
private theorem n10432_0_0j4 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10432_valid endpointValue10433_valid endpointPass10432_4
private theorem n10432_0_0j10 : SpanFeatureComponent (atomOwner ⟨10432,by decide⟩) 137 (⟨485288333,707788800,by decide,by decide⟩ : ℚ) (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10432_valid endpointValue10433_valid endpointPass10432_10
theorem atomReplay10432 : Numerics.SpanFeatureBounds (atomOwner ⟨10432,by decide⟩) (atomSpan ⟨10432,by decide⟩) (atomLeft ⟨10432,by decide⟩) (atomRight ⟨10432,by decide⟩) := by
  have hs : atomSpan ⟨10432,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10432,by decide⟩ = (⟨485288333,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10432,by decide⟩ = (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10432_0_0j0
  · exact n10432_0_0j1
  · exact n10432_0_0j2
  · exact n10432_0_0j3
  · exact n10432_0_0j4
  · exact n10432_0_0j5
  · exact n10432_0_0j6
  · exact n10432_0_0j7
  · exact n10432_0_0j8
  · exact n10432_0_0j9
  · exact n10432_0_0j10
private theorem n10433_0_0j0 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t0
private theorem n10433_0_0j1 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t1
private theorem n10433_0_0j2 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t2
private theorem n10433_0_0j3 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t3
private theorem n10433_0_0j5 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t5
private theorem n10433_0_0j6 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10433_0_0v (fun _ => activeSpan137) n10433_0_0t6
private theorem n10433_0_0j7 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t7
private theorem n10433_0_0j8 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t8
private theorem n10433_0_0j9 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10433_0_0v (by simp) n10433_0_0t9
private theorem n10433_0_0j4 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10433_valid endpointValue10434_valid endpointPass10433_4
private theorem n10433_0_0j10 : SpanFeatureComponent (atomOwner ⟨10433,by decide⟩) 137 (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) (⟨28758399,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10433_valid endpointValue10434_valid endpointPass10433_10
theorem atomReplay10433 : Numerics.SpanFeatureBounds (atomOwner ⟨10433,by decide⟩) (atomSpan ⟨10433,by decide⟩) (atomLeft ⟨10433,by decide⟩) (atomRight ⟨10433,by decide⟩) := by
  have hs : atomSpan ⟨10433,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10433,by decide⟩ = (⟨31058761483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10433,by decide⟩ = (⟨28758399,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10433_0_0j0
  · exact n10433_0_0j1
  · exact n10433_0_0j2
  · exact n10433_0_0j3
  · exact n10433_0_0j4
  · exact n10433_0_0j5
  · exact n10433_0_0j6
  · exact n10433_0_0j7
  · exact n10433_0_0j8
  · exact n10433_0_0j9
  · exact n10433_0_0j10
private theorem n10434_0_0j0 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t0
private theorem n10434_0_0j1 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t1
private theorem n10434_0_0j2 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t2
private theorem n10434_0_0j3 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t3
private theorem n10434_0_0j5 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t5
private theorem n10434_0_0j6 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10434_0_0v (fun _ => activeSpan137) n10434_0_0t6
private theorem n10434_0_0j7 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t7
private theorem n10434_0_0j8 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t8
private theorem n10434_0_0j9 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10434_0_0v (by simp) n10434_0_0t9
private theorem n10434_0_0j4 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10434_valid endpointValue10435_valid endpointPass10434_4
private theorem n10434_0_0j10 : SpanFeatureComponent (atomOwner ⟨10434,by decide⟩) 137 (⟨28758399,41943040,by decide,by decide⟩ : ℚ) (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10434_valid endpointValue10435_valid endpointPass10434_10
theorem atomReplay10434 : Numerics.SpanFeatureBounds (atomOwner ⟨10434,by decide⟩) (atomSpan ⟨10434,by decide⟩) (atomLeft ⟨10434,by decide⟩) (atomRight ⟨10434,by decide⟩) := by
  have hs : atomSpan ⟨10434,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10434,by decide⟩ = (⟨28758399,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10434,by decide⟩ = (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10434_0_0j0
  · exact n10434_0_0j1
  · exact n10434_0_0j2
  · exact n10434_0_0j3
  · exact n10434_0_0j4
  · exact n10434_0_0j5
  · exact n10434_0_0j6
  · exact n10434_0_0j7
  · exact n10434_0_0j8
  · exact n10434_0_0j9
  · exact n10434_0_0j10
private theorem n10435_0_0j0 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t0
private theorem n10435_0_0j1 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t1
private theorem n10435_0_0j2 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t2
private theorem n10435_0_0j3 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t3
private theorem n10435_0_0j5 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t5
private theorem n10435_0_0j6 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10435_0_0v (fun _ => activeSpan137) n10435_0_0t6
private theorem n10435_0_0j7 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t7
private theorem n10435_0_0j8 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t8
private theorem n10435_0_0j9 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10435_0_0v (by simp) n10435_0_0t9
private theorem n10435_0_0j4 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10435_valid endpointValue10436_valid endpointPass10435_4
private theorem n10435_0_0j10 : SpanFeatureComponent (atomOwner ⟨10435,by decide⟩) 137 (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) (⟨7582933,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10435_valid endpointValue10436_valid endpointPass10435_10
theorem atomReplay10435 : Numerics.SpanFeatureBounds (atomOwner ⟨10435,by decide⟩) (atomSpan ⟨10435,by decide⟩) (atomLeft ⟨10435,by decide⟩) (atomRight ⟨10435,by decide⟩) := by
  have hs : atomSpan ⟨10435,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10435,by decide⟩ = (⟨31059381617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10435,by decide⟩ = (⟨7582933,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10435_0_0j0
  · exact n10435_0_0j1
  · exact n10435_0_0j2
  · exact n10435_0_0j3
  · exact n10435_0_0j4
  · exact n10435_0_0j5
  · exact n10435_0_0j6
  · exact n10435_0_0j7
  · exact n10435_0_0j8
  · exact n10435_0_0j9
  · exact n10435_0_0j10
private theorem n10436_0_0j0 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t0
private theorem n10436_0_0j1 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t1
private theorem n10436_0_0j2 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t2
private theorem n10436_0_0j3 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t3
private theorem n10436_0_0j5 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t5
private theorem n10436_0_0j6 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10436_0_0v (fun _ => activeSpan137) n10436_0_0t6
private theorem n10436_0_0j7 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t7
private theorem n10436_0_0j8 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t8
private theorem n10436_0_0j9 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10436_0_0v (by simp) n10436_0_0t9
private theorem n10436_0_0j4 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10436_valid endpointValue10437_valid endpointPass10436_4
private theorem n10436_0_0j10 : SpanFeatureComponent (atomOwner ⟨10436,by decide⟩) 137 (⟨7582933,11059200,by decide,by decide⟩ : ℚ) (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10436_valid endpointValue10437_valid endpointPass10436_10
theorem atomReplay10436 : Numerics.SpanFeatureBounds (atomOwner ⟨10436,by decide⟩) (atomSpan ⟨10436,by decide⟩) (atomLeft ⟨10436,by decide⟩) (atomRight ⟨10436,by decide⟩) := by
  have hs : atomSpan ⟨10436,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10436,by decide⟩ = (⟨7582933,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10436,by decide⟩ = (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10436_0_0j0
  · exact n10436_0_0j1
  · exact n10436_0_0j2
  · exact n10436_0_0j3
  · exact n10436_0_0j4
  · exact n10436_0_0j5
  · exact n10436_0_0j6
  · exact n10436_0_0j7
  · exact n10436_0_0j8
  · exact n10436_0_0j9
  · exact n10436_0_0j10
private theorem n10437_0_0j0 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t0
private theorem n10437_0_0j1 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t1
private theorem n10437_0_0j2 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t2
private theorem n10437_0_0j3 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t3
private theorem n10437_0_0j5 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t5
private theorem n10437_0_0j6 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10437_0_0v (fun _ => activeSpan137) n10437_0_0t6
private theorem n10437_0_0j7 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t7
private theorem n10437_0_0j8 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t8
private theorem n10437_0_0j9 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10437_0_0v (by simp) n10437_0_0t9
private theorem n10437_0_0j4 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10437_valid endpointValue10438_valid endpointPass10437_4
private theorem n10437_0_0j10 : SpanFeatureComponent (atomOwner ⟨10437,by decide⟩) 137 (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10437_valid endpointValue10438_valid endpointPass10437_10
theorem atomReplay10437 : Numerics.SpanFeatureBounds (atomOwner ⟨10437,by decide⟩) (atomSpan ⟨10437,by decide⟩) (atomLeft ⟨10437,by decide⟩) (atomRight ⟨10437,by decide⟩) := by
  have hs : atomSpan ⟨10437,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10437,by decide⟩ = (⟨1150370621,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10437,by decide⟩ = (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10437_0_0j0
  · exact n10437_0_0j1
  · exact n10437_0_0j2
  · exact n10437_0_0j3
  · exact n10437_0_0j4
  · exact n10437_0_0j5
  · exact n10437_0_0j6
  · exact n10437_0_0j7
  · exact n10437_0_0j8
  · exact n10437_0_0j9
  · exact n10437_0_0j10
private theorem n10438_0_0j0 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t0
private theorem n10438_0_0j1 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t1
private theorem n10438_0_0j2 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t2
private theorem n10438_0_0j3 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t3
private theorem n10438_0_0j5 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t5
private theorem n10438_0_0j6 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10438_0_0v (fun _ => activeSpan137) n10438_0_0t6
private theorem n10438_0_0j7 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t7
private theorem n10438_0_0j8 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t8
private theorem n10438_0_0j9 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10438_0_0v (by simp) n10438_0_0t9
private theorem n10438_0_0j4 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10438_valid endpointValue10439_valid endpointPass10438_4
private theorem n10438_0_0j10 : SpanFeatureComponent (atomOwner ⟨10438,by decide⟩) 137 (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10438_valid endpointValue10439_valid endpointPass10438_10
theorem atomReplay10438 : Numerics.SpanFeatureBounds (atomOwner ⟨10438,by decide⟩) (atomSpan ⟨10438,by decide⟩) (atomLeft ⟨10438,by decide⟩) (atomRight ⟨10438,by decide⟩) := by
  have hs : atomSpan ⟨10438,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10438,by decide⟩ = (⟨3882540151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10438,by decide⟩ = (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10438_0_0j0
  · exact n10438_0_0j1
  · exact n10438_0_0j2
  · exact n10438_0_0j3
  · exact n10438_0_0j4
  · exact n10438_0_0j5
  · exact n10438_0_0j6
  · exact n10438_0_0j7
  · exact n10438_0_0j8
  · exact n10438_0_0j9
  · exact n10438_0_0j10
private theorem n10439_0_0j0 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t0
private theorem n10439_0_0j1 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t1
private theorem n10439_0_0j2 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t2
private theorem n10439_0_0j3 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t3
private theorem n10439_0_0j5 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t5
private theorem n10439_0_0j6 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10439_0_0v (fun _ => activeSpan137) n10439_0_0t6
private theorem n10439_0_0j7 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t7
private theorem n10439_0_0j8 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t8
private theorem n10439_0_0j9 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10439_0_0v (by simp) n10439_0_0t9
private theorem n10439_0_0j4 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10439_valid endpointValue10440_valid endpointPass10439_4
private theorem n10439_0_0j10 : SpanFeatureComponent (atomOwner ⟨10439,by decide⟩) 137 (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) (⟨17975089,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10439_valid endpointValue10440_valid endpointPass10439_10
theorem atomReplay10439 : Numerics.SpanFeatureBounds (atomOwner ⟨10439,by decide⟩) (atomSpan ⟨10439,by decide⟩) (atomLeft ⟨10439,by decide⟩) (atomRight ⟨10439,by decide⟩) := by
  have hs : atomSpan ⟨10439,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10439,by decide⟩ = (⟨6212127377,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10439,by decide⟩ = (⟨17975089,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10439_0_0j0
  · exact n10439_0_0j1
  · exact n10439_0_0j2
  · exact n10439_0_0j3
  · exact n10439_0_0j4
  · exact n10439_0_0j5
  · exact n10439_0_0j6
  · exact n10439_0_0j7
  · exact n10439_0_0j8
  · exact n10439_0_0j9
  · exact n10439_0_0j10
private theorem n10440_0_0j0 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t0
private theorem n10440_0_0j1 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t1
private theorem n10440_0_0j2 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t2
private theorem n10440_0_0j3 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t3
private theorem n10440_0_0j5 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t5
private theorem n10440_0_0j6 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10440_0_0v (fun _ => activeSpan137) n10440_0_0t6
private theorem n10440_0_0j7 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t7
private theorem n10440_0_0j8 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t8
private theorem n10440_0_0j9 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10440_0_0v (by simp) n10440_0_0t9
private theorem n10440_0_0j4 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10440_valid endpointValue10441_valid endpointPass10440_4
private theorem n10440_0_0j10 : SpanFeatureComponent (atomOwner ⟨10440,by decide⟩) 137 (⟨17975089,26214400,by decide,by decide⟩ : ℚ) (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10440_valid endpointValue10441_valid endpointPass10440_10
theorem atomReplay10440 : Numerics.SpanFeatureBounds (atomOwner ⟨10440,by decide⟩) (atomSpan ⟨10440,by decide⟩) (atomLeft ⟨10440,by decide⟩) (atomRight ⟨10440,by decide⟩) := by
  have hs : atomSpan ⟨10440,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10440,by decide⟩ = (⟨17975089,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10440,by decide⟩ = (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10440_0_0j0
  · exact n10440_0_0j1
  · exact n10440_0_0j2
  · exact n10440_0_0j3
  · exact n10440_0_0j4
  · exact n10440_0_0j5
  · exact n10440_0_0j6
  · exact n10440_0_0j7
  · exact n10440_0_0j8
  · exact n10440_0_0j9
  · exact n10440_0_0j10
private theorem n10441_0_0j0 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t0
private theorem n10441_0_0j1 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t1
private theorem n10441_0_0j2 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t2
private theorem n10441_0_0j3 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t3
private theorem n10441_0_0j5 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t5
private theorem n10441_0_0j6 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10441_0_0v (fun _ => activeSpan137) n10441_0_0t6
private theorem n10441_0_0j7 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t7
private theorem n10441_0_0j8 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t8
private theorem n10441_0_0j9 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10441_0_0v (by simp) n10441_0_0t9
private theorem n10441_0_0j4 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10441_valid endpointValue10442_valid endpointPass10441_4
private theorem n10441_0_0j10 : SpanFeatureComponent (atomOwner ⟨10441,by decide⟩) 137 (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10441_valid endpointValue10442_valid endpointPass10441_10
theorem atomReplay10441 : Numerics.SpanFeatureBounds (atomOwner ⟨10441,by decide⟩) (atomSpan ⟨10441,by decide⟩) (atomLeft ⟨10441,by decide⟩) (atomRight ⟨10441,by decide⟩) := by
  have hs : atomSpan ⟨10441,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10441,by decide⟩ = (⟨31061271923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10441,by decide⟩ = (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10441_0_0j0
  · exact n10441_0_0j1
  · exact n10441_0_0j2
  · exact n10441_0_0j3
  · exact n10441_0_0j4
  · exact n10441_0_0j5
  · exact n10441_0_0j6
  · exact n10441_0_0j7
  · exact n10441_0_0j8
  · exact n10441_0_0j9
  · exact n10441_0_0j10
private theorem n10442_0_0j0 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t0
private theorem n10442_0_0j1 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t1
private theorem n10442_0_0j2 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t2
private theorem n10442_0_0j3 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t3
private theorem n10442_0_0j5 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t5
private theorem n10442_0_0j6 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10442_0_0v (fun _ => activeSpan137) n10442_0_0t6
private theorem n10442_0_0j7 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t7
private theorem n10442_0_0j8 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t8
private theorem n10442_0_0j9 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10442_0_0v (by simp) n10442_0_0t9
private theorem n10442_0_0j4 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10442_valid endpointValue10443_valid endpointPass10442_4
private theorem n10442_0_0j10 : SpanFeatureComponent (atomOwner ⟨10442,by decide⟩) 137 (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10442_valid endpointValue10443_valid endpointPass10442_10
theorem atomReplay10442 : Numerics.SpanFeatureBounds (atomOwner ⟨10442,by decide⟩) (atomSpan ⟨10442,by decide⟩) (atomLeft ⟨10442,by decide⟩) (atomRight ⟨10442,by decide⟩) := by
  have hs : atomSpan ⟨10442,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10442,by decide⟩ = (⟨3882698909,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10442,by decide⟩ = (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10442_0_0j0
  · exact n10442_0_0j1
  · exact n10442_0_0j2
  · exact n10442_0_0j3
  · exact n10442_0_0j4
  · exact n10442_0_0j5
  · exact n10442_0_0j6
  · exact n10442_0_0j7
  · exact n10442_0_0j8
  · exact n10442_0_0j9
  · exact n10442_0_0j10
private theorem n10443_0_0j0 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t0
private theorem n10443_0_0j1 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t1
private theorem n10443_0_0j2 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t2
private theorem n10443_0_0j3 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t3
private theorem n10443_0_0j5 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t5
private theorem n10443_0_0j6 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10443_0_0v (fun _ => activeSpan137) n10443_0_0t6
private theorem n10443_0_0j7 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t7
private theorem n10443_0_0j8 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t8
private theorem n10443_0_0j9 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10443_0_0v (by simp) n10443_0_0t9
private theorem n10443_0_0j4 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10443_valid endpointValue10444_valid endpointPass10443_4
private theorem n10443_0_0j10 : SpanFeatureComponent (atomOwner ⟨10443,by decide⟩) 137 (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) (⟨2426737,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10443_valid endpointValue10444_valid endpointPass10443_10
theorem atomReplay10443 : Numerics.SpanFeatureBounds (atomOwner ⟨10443,by decide⟩) (atomSpan ⟨10443,by decide⟩) (atomLeft ⟨10443,by decide⟩) (atomRight ⟨10443,by decide⟩) := by
  have hs : atomSpan ⟨10443,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10443,by decide⟩ = (⟨1150441179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10443,by decide⟩ = (⟨2426737,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10443_0_0j0
  · exact n10443_0_0j1
  · exact n10443_0_0j2
  · exact n10443_0_0j3
  · exact n10443_0_0j4
  · exact n10443_0_0j5
  · exact n10443_0_0j6
  · exact n10443_0_0j7
  · exact n10443_0_0j8
  · exact n10443_0_0j9
  · exact n10443_0_0j10
private theorem n10444_0_0j0 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t0
private theorem n10444_0_0j1 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t1
private theorem n10444_0_0j2 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t2
private theorem n10444_0_0j3 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t3
private theorem n10444_0_0j5 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t5
private theorem n10444_0_0j6 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10444_0_0v (fun _ => activeSpan137) n10444_0_0t6
private theorem n10444_0_0j7 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t7
private theorem n10444_0_0j8 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t8
private theorem n10444_0_0j9 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10444_0_0v (by simp) n10444_0_0t9
private theorem n10444_0_0j4 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10444_valid endpointValue10445_valid endpointPass10444_4
private theorem n10444_0_0j10 : SpanFeatureComponent (atomOwner ⟨10444,by decide⟩) 137 (⟨2426737,3538944,by decide,by decide⟩ : ℚ) (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10444_valid endpointValue10445_valid endpointPass10444_10
theorem atomReplay10444 : Numerics.SpanFeatureBounds (atomOwner ⟨10444,by decide⟩) (atomSpan ⟨10444,by decide⟩) (atomLeft ⟨10444,by decide⟩) (atomRight ⟨10444,by decide⟩) := by
  have hs : atomSpan ⟨10444,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10444,by decide⟩ = (⟨2426737,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10444,by decide⟩ = (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10444_0_0j0
  · exact n10444_0_0j1
  · exact n10444_0_0j2
  · exact n10444_0_0j3
  · exact n10444_0_0j4
  · exact n10444_0_0j5
  · exact n10444_0_0j6
  · exact n10444_0_0j7
  · exact n10444_0_0j8
  · exact n10444_0_0j9
  · exact n10444_0_0j10
private theorem n10445_0_0j0 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t0
private theorem n10445_0_0j1 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t1
private theorem n10445_0_0j2 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t2
private theorem n10445_0_0j3 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t3
private theorem n10445_0_0j5 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t5
private theorem n10445_0_0j6 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10445_0_0v (fun _ => activeSpan137) n10445_0_0t6
private theorem n10445_0_0j7 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t7
private theorem n10445_0_0j8 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t8
private theorem n10445_0_0j9 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10445_0_0v (by simp) n10445_0_0t9
private theorem n10445_0_0j4 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10445_valid endpointValue10446_valid endpointPass10445_4
private theorem n10445_0_0j10 : SpanFeatureComponent (atomOwner ⟨10445,by decide⟩) 137 (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) (⟨143809633,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10445_valid endpointValue10446_valid endpointPass10445_10
theorem atomReplay10445 : Numerics.SpanFeatureBounds (atomOwner ⟨10445,by decide⟩) (atomSpan ⟨10445,by decide⟩) (atomLeft ⟨10445,by decide⟩) (atomRight ⟨10445,by decide⟩) := by
  have hs : atomSpan ⟨10445,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10445,by decide⟩ = (⟨31062556567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10445,by decide⟩ = (⟨143809633,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10445_0_0j0
  · exact n10445_0_0j1
  · exact n10445_0_0j2
  · exact n10445_0_0j3
  · exact n10445_0_0j4
  · exact n10445_0_0j5
  · exact n10445_0_0j6
  · exact n10445_0_0j7
  · exact n10445_0_0j8
  · exact n10445_0_0j9
  · exact n10445_0_0j10
private theorem n10446_0_0j0 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t0
private theorem n10446_0_0j1 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t1
private theorem n10446_0_0j2 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t2
private theorem n10446_0_0j3 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t3
private theorem n10446_0_0j5 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t5
private theorem n10446_0_0j6 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10446_0_0v (fun _ => activeSpan137) n10446_0_0t6
private theorem n10446_0_0j7 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t7
private theorem n10446_0_0j8 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t8
private theorem n10446_0_0j9 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10446_0_0v (by simp) n10446_0_0t9
private theorem n10446_0_0j4 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10446_valid endpointValue10447_valid endpointPass10446_4
private theorem n10446_0_0j10 : SpanFeatureComponent (atomOwner ⟨10446,by decide⟩) 137 (⟨143809633,209715200,by decide,by decide⟩ : ℚ) (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10446_valid endpointValue10447_valid endpointPass10446_10
theorem atomReplay10446 : Numerics.SpanFeatureBounds (atomOwner ⟨10446,by decide⟩) (atomSpan ⟨10446,by decide⟩) (atomLeft ⟨10446,by decide⟩) (atomRight ⟨10446,by decide⟩) := by
  have hs : atomSpan ⟨10446,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10446,by decide⟩ = (⟨143809633,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10446,by decide⟩ = (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10446_0_0j0
  · exact n10446_0_0j1
  · exact n10446_0_0j2
  · exact n10446_0_0j3
  · exact n10446_0_0j4
  · exact n10446_0_0j5
  · exact n10446_0_0j6
  · exact n10446_0_0j7
  · exact n10446_0_0j8
  · exact n10446_0_0j9
  · exact n10446_0_0j10
private theorem n10447_0_0j0 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t0
private theorem n10447_0_0j1 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t1
private theorem n10447_0_0j2 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t2
private theorem n10447_0_0j3 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t3
private theorem n10447_0_0j5 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t5
private theorem n10447_0_0j6 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10447_0_0v (fun _ => activeSpan137) n10447_0_0t6
private theorem n10447_0_0j7 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t7
private theorem n10447_0_0j8 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t8
private theorem n10447_0_0j9 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10447_0_0v (by simp) n10447_0_0t9
private theorem n10447_0_0j4 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10447_valid endpointValue10448_valid endpointPass10447_4
private theorem n10447_0_0j10 : SpanFeatureComponent (atomOwner ⟨10447,by decide⟩) 137 (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) (⟨485367697,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10447_valid endpointValue10448_valid endpointPass10447_10
theorem atomReplay10447 : Numerics.SpanFeatureBounds (atomOwner ⟨10447,by decide⟩) (atomSpan ⟨10447,by decide⟩) (atomLeft ⟨10447,by decide⟩) (atomRight ⟨10447,by decide⟩) := by
  have hs : atomSpan ⟨10447,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10447,by decide⟩ = (⟨31063206077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10447,by decide⟩ = (⟨485367697,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10447_0_0j0
  · exact n10447_0_0j1
  · exact n10447_0_0j2
  · exact n10447_0_0j3
  · exact n10447_0_0j4
  · exact n10447_0_0j5
  · exact n10447_0_0j6
  · exact n10447_0_0j7
  · exact n10447_0_0j8
  · exact n10447_0_0j9
  · exact n10447_0_0j10
private theorem n10448_0_0j0 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t0
private theorem n10448_0_0j1 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t1
private theorem n10448_0_0j2 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t2
private theorem n10448_0_0j3 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t3
private theorem n10448_0_0j5 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t5
private theorem n10448_0_0j6 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10448_0_0v (fun _ => activeSpan137) n10448_0_0t6
private theorem n10448_0_0j7 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t7
private theorem n10448_0_0j8 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t8
private theorem n10448_0_0j9 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10448_0_0v (by simp) n10448_0_0t9
private theorem n10448_0_0j4 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10448_valid endpointValue10449_valid endpointPass10448_4
private theorem n10448_0_0j10 : SpanFeatureComponent (atomOwner ⟨10448,by decide⟩) 137 (⟨485367697,707788800,by decide,by decide⟩ : ℚ) (⟨230102669,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10448_valid endpointValue10449_valid endpointPass10448_10
theorem atomReplay10448 : Numerics.SpanFeatureBounds (atomOwner ⟨10448,by decide⟩) (atomSpan ⟨10448,by decide⟩) (atomLeft ⟨10448,by decide⟩) (atomRight ⟨10448,by decide⟩) := by
  have hs : atomSpan ⟨10448,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10448,by decide⟩ = (⟨485367697,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10448,by decide⟩ = (⟨230102669,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10448_0_0j0
  · exact n10448_0_0j1
  · exact n10448_0_0j2
  · exact n10448_0_0j3
  · exact n10448_0_0j4
  · exact n10448_0_0j5
  · exact n10448_0_0j6
  · exact n10448_0_0j7
  · exact n10448_0_0j8
  · exact n10448_0_0j9
  · exact n10448_0_0j10
private theorem n10449_0_0j0 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t0
private theorem n10449_0_0j1 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t1
private theorem n10449_0_0j2 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t2
private theorem n10449_0_0j3 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t3
private theorem n10449_0_0j5 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t5
private theorem n10449_0_0j6 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10449_0_0v (fun _ => activeSpan137) n10449_0_0t6
private theorem n10449_0_0j7 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t7
private theorem n10449_0_0j8 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t8
private theorem n10449_0_0j9 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10449_0_0v (by simp) n10449_0_0t9
private theorem n10449_0_0j4 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10449_valid endpointValue10450_valid endpointPass10449_4
private theorem n10449_0_0j10 : SpanFeatureComponent (atomOwner ⟨10449,by decide⟩) 137 (⟨230102669,335544320,by decide,by decide⟩ : ℚ) (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10449_valid endpointValue10450_valid endpointPass10449_10
theorem atomReplay10449 : Numerics.SpanFeatureBounds (atomOwner ⟨10449,by decide⟩) (atomSpan ⟨10449,by decide⟩) (atomLeft ⟨10449,by decide⟩) (atomRight ⟨10449,by decide⟩) := by
  have hs : atomSpan ⟨10449,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10449,by decide⟩ = (⟨230102669,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10449,by decide⟩ = (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10449_0_0j0
  · exact n10449_0_0j1
  · exact n10449_0_0j2
  · exact n10449_0_0j3
  · exact n10449_0_0j4
  · exact n10449_0_0j5
  · exact n10449_0_0j6
  · exact n10449_0_0j7
  · exact n10449_0_0j8
  · exact n10449_0_0j9
  · exact n10449_0_0j10
private theorem n10450_0_0j0 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t0
private theorem n10450_0_0j1 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t1
private theorem n10450_0_0j2 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t2
private theorem n10450_0_0j3 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t3
private theorem n10450_0_0j5 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t5
private theorem n10450_0_0j6 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10450_0_0v (fun _ => activeSpan137) n10450_0_0t6
private theorem n10450_0_0j7 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t7
private theorem n10450_0_0j8 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t8
private theorem n10450_0_0j9 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10450_0_0v (by simp) n10450_0_0t9
private theorem n10450_0_0j4 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10450_valid endpointValue10451_valid endpointPass10450_4
private theorem n10450_0_0j10 : SpanFeatureComponent (atomOwner ⟨10450,by decide⟩) 137 (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10450_valid endpointValue10451_valid endpointPass10450_10
theorem atomReplay10450 : Numerics.SpanFeatureBounds (atomOwner ⟨10450,by decide⟩) (atomSpan ⟨10450,by decide⟩) (atomLeft ⟨10450,by decide⟩) (atomRight ⟨10450,by decide⟩) := by
  have hs : atomSpan ⟨10450,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10450,by decide⟩ = (⟨3883023649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10450,by decide⟩ = (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10450_0_0j0
  · exact n10450_0_0j1
  · exact n10450_0_0j2
  · exact n10450_0_0j3
  · exact n10450_0_0j4
  · exact n10450_0_0j5
  · exact n10450_0_0j6
  · exact n10450_0_0j7
  · exact n10450_0_0j8
  · exact n10450_0_0j9
  · exact n10450_0_0j10
private theorem n10451_0_0j0 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t0
private theorem n10451_0_0j1 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t1
private theorem n10451_0_0j2 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t2
private theorem n10451_0_0j3 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t3
private theorem n10451_0_0j5 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t5
private theorem n10451_0_0j6 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10451_0_0v (fun _ => activeSpan137) n10451_0_0t6
private theorem n10451_0_0j7 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t7
private theorem n10451_0_0j8 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t8
private theorem n10451_0_0j9 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10451_0_0v (by simp) n10451_0_0t9
private theorem n10451_0_0j4 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10451_valid endpointValue10452_valid endpointPass10451_4
private theorem n10451_0_0j10 : SpanFeatureComponent (atomOwner ⟨10451,by decide⟩) 137 (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) (⟨4389,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10451_valid endpointValue10452_valid endpointPass10451_10
theorem atomReplay10451 : Numerics.SpanFeatureBounds (atomOwner ⟨10451,by decide⟩) (atomSpan ⟨10451,by decide⟩) (atomLeft ⟨10451,by decide⟩) (atomRight ⟨10451,by decide⟩) := by
  have hs : atomSpan ⟨10451,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10451,by decide⟩ = (⟨31064519233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10451,by decide⟩ = (⟨4389,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10451_0_0j0
  · exact n10451_0_0j1
  · exact n10451_0_0j2
  · exact n10451_0_0j3
  · exact n10451_0_0j4
  · exact n10451_0_0j5
  · exact n10451_0_0j6
  · exact n10451_0_0j7
  · exact n10451_0_0j8
  · exact n10451_0_0j9
  · exact n10451_0_0j10
private theorem n10452_0_0j0 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t0
private theorem n10452_0_0j1 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t1
private theorem n10452_0_0j2 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t2
private theorem n10452_0_0j3 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t3
private theorem n10452_0_0j5 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t5
private theorem n10452_0_0j6 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10452_0_0v (fun _ => activeSpan137) n10452_0_0t6
private theorem n10452_0_0j7 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t7
private theorem n10452_0_0j8 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t8
private theorem n10452_0_0j9 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10452_0_0v (by simp) n10452_0_0t9
private theorem n10452_0_0j4 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10452_valid endpointValue10453_valid endpointPass10452_4
private theorem n10452_0_0j10 : SpanFeatureComponent (atomOwner ⟨10452,by decide⟩) 137 (⟨4389,6400,by decide,by decide⟩ : ℚ) (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10452_valid endpointValue10453_valid endpointPass10452_10
theorem atomReplay10452 : Numerics.SpanFeatureBounds (atomOwner ⟨10452,by decide⟩) (atomSpan ⟨10452,by decide⟩) (atomLeft ⟨10452,by decide⟩) (atomRight ⟨10452,by decide⟩) := by
  have hs : atomSpan ⟨10452,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10452,by decide⟩ = (⟨4389,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10452,by decide⟩ = (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10452_0_0j0
  · exact n10452_0_0j1
  · exact n10452_0_0j2
  · exact n10452_0_0j3
  · exact n10452_0_0j4
  · exact n10452_0_0j5
  · exact n10452_0_0j6
  · exact n10452_0_0j7
  · exact n10452_0_0j8
  · exact n10452_0_0j9
  · exact n10452_0_0j10
private theorem n10453_0_0j0 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t0
private theorem n10453_0_0j1 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t1
private theorem n10453_0_0j2 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t2
private theorem n10453_0_0j3 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t3
private theorem n10453_0_0j5 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t5
private theorem n10453_0_0j6 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10453_0_0v (fun _ => activeSpan137) n10453_0_0t6
private theorem n10453_0_0j7 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t7
private theorem n10453_0_0j8 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t8
private theorem n10453_0_0j9 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10453_0_0v (by simp) n10453_0_0t9
private theorem n10453_0_0j4 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10453_valid endpointValue10454_valid endpointPass10453_4
private theorem n10453_0_0j10 : SpanFeatureComponent (atomOwner ⟨10453,by decide⟩) 137 (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10453_valid endpointValue10454_valid endpointPass10453_10
theorem atomReplay10453 : Numerics.SpanFeatureBounds (atomOwner ⟨10453,by decide⟩) (atomSpan ⟨10453,by decide⟩) (atomLeft ⟨10453,by decide⟩) (atomRight ⟨10453,by decide⟩) := by
  have hs : atomSpan ⟨10453,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10453,by decide⟩ = (⟨31065182783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10453,by decide⟩ = (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10453_0_0j0
  · exact n10453_0_0j1
  · exact n10453_0_0j2
  · exact n10453_0_0j3
  · exact n10453_0_0j4
  · exact n10453_0_0j5
  · exact n10453_0_0j6
  · exact n10453_0_0j7
  · exact n10453_0_0j8
  · exact n10453_0_0j9
  · exact n10453_0_0j10
private theorem n10454_0_0j0 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t0
private theorem n10454_0_0j1 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t1
private theorem n10454_0_0j2 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t2
private theorem n10454_0_0j3 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t3
private theorem n10454_0_0j5 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t5
private theorem n10454_0_0j6 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10454_0_0v (fun _ => activeSpan137) n10454_0_0t6
private theorem n10454_0_0j7 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t7
private theorem n10454_0_0j8 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t8
private theorem n10454_0_0j9 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10454_0_0v (by simp) n10454_0_0t9
private theorem n10454_0_0j4 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10454_valid endpointValue10455_valid endpointPass10454_4
private theorem n10454_0_0j10 : SpanFeatureComponent (atomOwner ⟨10454,by decide⟩) 137 (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10454_valid endpointValue10455_valid endpointPass10454_10
theorem atomReplay10454 : Numerics.SpanFeatureBounds (atomOwner ⟨10454,by decide⟩) (atomSpan ⟨10454,by decide⟩) (atomLeft ⟨10454,by decide⟩) (atomRight ⟨10454,by decide⟩) := by
  have hs : atomSpan ⟨10454,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10454,by decide⟩ = (⟨776637907,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10454,by decide⟩ = (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10454_0_0j0
  · exact n10454_0_0j1
  · exact n10454_0_0j2
  · exact n10454_0_0j3
  · exact n10454_0_0j4
  · exact n10454_0_0j5
  · exact n10454_0_0j6
  · exact n10454_0_0j7
  · exact n10454_0_0j8
  · exact n10454_0_0j9
  · exact n10454_0_0j10
private theorem n10455_0_0j0 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t0
private theorem n10455_0_0j1 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t1
private theorem n10455_0_0j2 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t2
private theorem n10455_0_0j3 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t3
private theorem n10455_0_0j5 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t5
private theorem n10455_0_0j6 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10455_0_0v (fun _ => activeSpan137) n10455_0_0t6
private theorem n10455_0_0j7 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t7
private theorem n10455_0_0j8 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t8
private theorem n10455_0_0j9 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10455_0_0v (by simp) n10455_0_0t9
private theorem n10455_0_0j4 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10455_valid endpointValue10456_valid endpointPass10455_4
private theorem n10455_0_0j10 : SpanFeatureComponent (atomOwner ⟨10455,by decide⟩) 137 (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) (⟨485409167,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10455_valid endpointValue10456_valid endpointPass10455_10
theorem atomReplay10455 : Numerics.SpanFeatureBounds (atomOwner ⟨10455,by decide⟩) (atomSpan ⟨10455,by decide⟩) (atomLeft ⟨10455,by decide⟩) (atomRight ⟨10455,by decide⟩) := by
  have hs : atomSpan ⟨10455,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10455,by decide⟩ = (⟨1150587071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10455,by decide⟩ = (⟨485409167,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10455_0_0j0
  · exact n10455_0_0j1
  · exact n10455_0_0j2
  · exact n10455_0_0j3
  · exact n10455_0_0j4
  · exact n10455_0_0j5
  · exact n10455_0_0j6
  · exact n10455_0_0j7
  · exact n10455_0_0j8
  · exact n10455_0_0j9
  · exact n10455_0_0j10
private theorem n10456_0_0j0 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t0
private theorem n10456_0_0j1 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t1
private theorem n10456_0_0j2 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t2
private theorem n10456_0_0j3 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t3
private theorem n10456_0_0j5 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t5
private theorem n10456_0_0j6 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10456_0_0v (fun _ => activeSpan137) n10456_0_0t6
private theorem n10456_0_0j7 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t7
private theorem n10456_0_0j8 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t8
private theorem n10456_0_0j9 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10456_0_0v (by simp) n10456_0_0t9
private theorem n10456_0_0j4 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10456_valid endpointValue10457_valid endpointPass10456_4
private theorem n10456_0_0j10 : SpanFeatureComponent (atomOwner ⟨10456,by decide⟩) 137 (⟨485409167,707788800,by decide,by decide⟩ : ℚ) (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10456_valid endpointValue10457_valid endpointPass10456_10
theorem atomReplay10456 : Numerics.SpanFeatureBounds (atomOwner ⟨10456,by decide⟩) (atomSpan ⟨10456,by decide⟩) (atomLeft ⟨10456,by decide⟩) (atomRight ⟨10456,by decide⟩) := by
  have hs : atomSpan ⟨10456,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10456,by decide⟩ = (⟨485409167,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10456,by decide⟩ = (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10456_0_0j0
  · exact n10456_0_0j1
  · exact n10456_0_0j2
  · exact n10456_0_0j3
  · exact n10456_0_0j4
  · exact n10456_0_0j5
  · exact n10456_0_0j6
  · exact n10456_0_0j7
  · exact n10456_0_0j8
  · exact n10456_0_0j9
  · exact n10456_0_0j10
private theorem n10457_0_0j0 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t0
private theorem n10457_0_0j1 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t1
private theorem n10457_0_0j2 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t2
private theorem n10457_0_0j3 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t3
private theorem n10457_0_0j5 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t5
private theorem n10457_0_0j6 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10457_0_0v (fun _ => activeSpan137) n10457_0_0t6
private theorem n10457_0_0j7 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t7
private theorem n10457_0_0j8 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t8
private theorem n10457_0_0j9 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10457_0_0v (by simp) n10457_0_0t9
private theorem n10457_0_0j4 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10457_valid endpointValue10458_valid endpointPass10457_4
private theorem n10457_0_0j10 : SpanFeatureComponent (atomOwner ⟨10457,by decide⟩) 137 (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) (⟨143828063,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10457_valid endpointValue10458_valid endpointPass10457_10
theorem atomReplay10457 : Numerics.SpanFeatureBounds (atomOwner ⟨10457,by decide⟩) (atomSpan ⟨10457,by decide⟩) (atomLeft ⟨10457,by decide⟩) (atomRight ⟨10457,by decide⟩) := by
  have hs : atomSpan ⟨10457,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10457,by decide⟩ = (⟨31066523587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10457,by decide⟩ = (⟨143828063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10457_0_0j0
  · exact n10457_0_0j1
  · exact n10457_0_0j2
  · exact n10457_0_0j3
  · exact n10457_0_0j4
  · exact n10457_0_0j5
  · exact n10457_0_0j6
  · exact n10457_0_0j7
  · exact n10457_0_0j8
  · exact n10457_0_0j9
  · exact n10457_0_0j10
private theorem n10458_0_0j0 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t0
private theorem n10458_0_0j1 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t1
private theorem n10458_0_0j2 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t2
private theorem n10458_0_0j3 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t3
private theorem n10458_0_0j5 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t5
private theorem n10458_0_0j6 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10458_0_0v (fun _ => activeSpan137) n10458_0_0t6
private theorem n10458_0_0j7 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t7
private theorem n10458_0_0j8 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t8
private theorem n10458_0_0j9 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10458_0_0v (by simp) n10458_0_0t9
private theorem n10458_0_0j4 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10458_valid endpointValue10459_valid endpointPass10458_4
private theorem n10458_0_0j10 : SpanFeatureComponent (atomOwner ⟨10458,by decide⟩) 137 (⟨143828063,209715200,by decide,by decide⟩ : ℚ) (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10458_valid endpointValue10459_valid endpointPass10458_10
theorem atomReplay10458 : Numerics.SpanFeatureBounds (atomOwner ⟨10458,by decide⟩) (atomSpan ⟨10458,by decide⟩) (atomLeft ⟨10458,by decide⟩) (atomRight ⟨10458,by decide⟩) := by
  have hs : atomSpan ⟨10458,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10458,by decide⟩ = (⟨143828063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10458,by decide⟩ = (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10458_0_0j0
  · exact n10458_0_0j1
  · exact n10458_0_0j2
  · exact n10458_0_0j3
  · exact n10458_0_0j4
  · exact n10458_0_0j5
  · exact n10458_0_0j6
  · exact n10458_0_0j7
  · exact n10458_0_0j8
  · exact n10458_0_0j9
  · exact n10458_0_0j10
private theorem n10459_0_0j0 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t0
private theorem n10459_0_0j1 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t1
private theorem n10459_0_0j2 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t2
private theorem n10459_0_0j3 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t3
private theorem n10459_0_0j5 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t5
private theorem n10459_0_0j6 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10459_0_0v (fun _ => activeSpan137) n10459_0_0t6
private theorem n10459_0_0j7 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t7
private theorem n10459_0_0j8 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t8
private theorem n10459_0_0j9 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10459_0_0v (by simp) n10459_0_0t9
private theorem n10459_0_0j4 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10459_valid endpointValue10460_valid endpointPass10459_4
private theorem n10459_0_0j10 : SpanFeatureComponent (atomOwner ⟨10459,by decide⟩) 137 (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) (⟨60678791,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10459_valid endpointValue10460_valid endpointPass10459_10
theorem atomReplay10459 : Numerics.SpanFeatureBounds (atomOwner ⟨10459,by decide⟩) (atomSpan ⟨10459,by decide⟩) (atomLeft ⟨10459,by decide⟩) (atomRight ⟨10459,by decide⟩) := by
  have hs : atomSpan ⟨10459,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10459,by decide⟩ = (⟨6213440149,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10459,by decide⟩ = (⟨60678791,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10459_0_0j0
  · exact n10459_0_0j1
  · exact n10459_0_0j2
  · exact n10459_0_0j3
  · exact n10459_0_0j4
  · exact n10459_0_0j5
  · exact n10459_0_0j6
  · exact n10459_0_0j7
  · exact n10459_0_0j8
  · exact n10459_0_0j9
  · exact n10459_0_0j10
private theorem n10460_0_0j0 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t0
private theorem n10460_0_0j1 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t1
private theorem n10460_0_0j2 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t2
private theorem n10460_0_0j3 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t3
private theorem n10460_0_0j5 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t5
private theorem n10460_0_0j6 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10460_0_0v (fun _ => activeSpan137) n10460_0_0t6
private theorem n10460_0_0j7 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t7
private theorem n10460_0_0j8 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t8
private theorem n10460_0_0j9 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10460_0_0v (by simp) n10460_0_0t9
private theorem n10460_0_0j4 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10460_valid endpointValue10461_valid endpointPass10460_4
private theorem n10460_0_0j10 : SpanFeatureComponent (atomOwner ⟨10460,by decide⟩) 137 (⟨60678791,88473600,by decide,by decide⟩ : ℚ) (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10460_valid endpointValue10461_valid endpointPass10460_10
theorem atomReplay10460 : Numerics.SpanFeatureBounds (atomOwner ⟨10460,by decide⟩) (atomSpan ⟨10460,by decide⟩) (atomLeft ⟨10460,by decide⟩) (atomRight ⟨10460,by decide⟩) := by
  have hs : atomSpan ⟨10460,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10460,by decide⟩ = (⟨60678791,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10460,by decide⟩ = (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10460_0_0j0
  · exact n10460_0_0j1
  · exact n10460_0_0j2
  · exact n10460_0_0j3
  · exact n10460_0_0j4
  · exact n10460_0_0j5
  · exact n10460_0_0j6
  · exact n10460_0_0j7
  · exact n10460_0_0j8
  · exact n10460_0_0j9
  · exact n10460_0_0j10
private theorem n10461_0_0j0 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t0
private theorem n10461_0_0j1 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t1
private theorem n10461_0_0j2 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t2
private theorem n10461_0_0j3 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t3
private theorem n10461_0_0j5 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t5
private theorem n10461_0_0j6 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10461_0_0v (fun _ => activeSpan137) n10461_0_0t6
private theorem n10461_0_0j7 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t7
private theorem n10461_0_0j8 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t8
private theorem n10461_0_0j9 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10461_0_0v (by simp) n10461_0_0t9
private theorem n10461_0_0j4 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10461_valid endpointValue10462_valid endpointPass10461_4
private theorem n10461_0_0j10 : SpanFeatureComponent (atomOwner ⟨10461,by decide⟩) 137 (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10461_valid endpointValue10462_valid endpointPass10461_10
theorem atomReplay10461 : Numerics.SpanFeatureBounds (atomOwner ⟨10461,by decide⟩) (atomSpan ⟨10461,by decide⟩) (atomLeft ⟨10461,by decide⟩) (atomRight ⟨10461,by decide⟩) := by
  have hs : atomSpan ⟨10461,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10461,by decide⟩ = (⟨1150662309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10461,by decide⟩ = (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10461_0_0j0
  · exact n10461_0_0j1
  · exact n10461_0_0j2
  · exact n10461_0_0j3
  · exact n10461_0_0j4
  · exact n10461_0_0j5
  · exact n10461_0_0j6
  · exact n10461_0_0j7
  · exact n10461_0_0j8
  · exact n10461_0_0j9
  · exact n10461_0_0j10
private theorem n10462_0_0j0 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t0
private theorem n10462_0_0j1 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t1
private theorem n10462_0_0j2 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t2
private theorem n10462_0_0j3 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t3
private theorem n10462_0_0j5 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t5
private theorem n10462_0_0j6 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10462_0_0v (fun _ => activeSpan137) n10462_0_0t6
private theorem n10462_0_0j7 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t7
private theorem n10462_0_0j8 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t8
private theorem n10462_0_0j9 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10462_0_0v (by simp) n10462_0_0t9
private theorem n10462_0_0j4 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10462_valid endpointValue10463_valid endpointPass10462_4
private theorem n10462_0_0j10 : SpanFeatureComponent (atomOwner ⟨10462,by decide⟩) 137 (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10462_valid endpointValue10463_valid endpointPass10462_10
theorem atomReplay10462 : Numerics.SpanFeatureBounds (atomOwner ⟨10462,by decide⟩) (atomSpan ⟨10462,by decide⟩) (atomLeft ⟨10462,by decide⟩) (atomRight ⟨10462,by decide⟩) := by
  have hs : atomSpan ⟨10462,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10462,by decide⟩ = (⟨3883528099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10462,by decide⟩ = (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10462_0_0j0
  · exact n10462_0_0j1
  · exact n10462_0_0j2
  · exact n10462_0_0j3
  · exact n10462_0_0j4
  · exact n10462_0_0j5
  · exact n10462_0_0j6
  · exact n10462_0_0j7
  · exact n10462_0_0j8
  · exact n10462_0_0j9
  · exact n10462_0_0j10
private theorem n10463_0_0j0 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t0
private theorem n10463_0_0j1 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t1
private theorem n10463_0_0j2 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t2
private theorem n10463_0_0j3 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t3
private theorem n10463_0_0j5 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t5
private theorem n10463_0_0j6 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10463_0_0v (fun _ => activeSpan137) n10463_0_0t6
private theorem n10463_0_0j7 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t7
private theorem n10463_0_0j8 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t8
private theorem n10463_0_0j9 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10463_0_0v (by simp) n10463_0_0t9
private theorem n10463_0_0j4 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10463_valid endpointValue10464_valid endpointPass10463_4
private theorem n10463_0_0j10 : SpanFeatureComponent (atomOwner ⟨10463,by decide⟩) 137 (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) (⟨3595939,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10463_valid endpointValue10464_valid endpointPass10463_10
theorem atomReplay10463 : Numerics.SpanFeatureBounds (atomOwner ⟨10463,by decide⟩) (atomSpan ⟨10463,by decide⟩) (atomLeft ⟨10463,by decide⟩) (atomRight ⟨10463,by decide⟩) := by
  have hs : atomSpan ⟨10463,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10463,by decide⟩ = (⟨31068568333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10463,by decide⟩ = (⟨3595939,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10463_0_0j0
  · exact n10463_0_0j1
  · exact n10463_0_0j2
  · exact n10463_0_0j3
  · exact n10463_0_0j4
  · exact n10463_0_0j5
  · exact n10463_0_0j6
  · exact n10463_0_0j7
  · exact n10463_0_0j8
  · exact n10463_0_0j9
  · exact n10463_0_0j10

theorem replayPart326 : CoversIndices AtomReplayed 10432 10464 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10432 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10432
  · intro h
    exact atomReplay10433
  · intro h
    exact atomReplay10434
  · intro h
    exact atomReplay10435
  · intro h
    exact atomReplay10436
  · intro h
    exact atomReplay10437
  · intro h
    exact atomReplay10438
  · intro h
    exact atomReplay10439
  · intro h
    exact atomReplay10440
  · intro h
    exact atomReplay10441
  · intro h
    exact atomReplay10442
  · intro h
    exact atomReplay10443
  · intro h
    exact atomReplay10444
  · intro h
    exact atomReplay10445
  · intro h
    exact atomReplay10446
  · intro h
    exact atomReplay10447
  · intro h
    exact atomReplay10448
  · intro h
    exact atomReplay10449
  · intro h
    exact atomReplay10450
  · intro h
    exact atomReplay10451
  · intro h
    exact atomReplay10452
  · intro h
    exact atomReplay10453
  · intro h
    exact atomReplay10454
  · intro h
    exact atomReplay10455
  · intro h
    exact atomReplay10456
  · intro h
    exact atomReplay10457
  · intro h
    exact atomReplay10458
  · intro h
    exact atomReplay10459
  · intro h
    exact atomReplay10460
  · intro h
    exact atomReplay10461
  · intro h
    exact atomReplay10462
  · intro h
    exact atomReplay10463
end Frankl.CertificateFeature
