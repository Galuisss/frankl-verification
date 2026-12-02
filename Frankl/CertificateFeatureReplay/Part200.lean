import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part200
import Frankl.CertificateFeatureReplay.Part198
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6400_0_0j0 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t0
private theorem n6400_0_0j1 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t1
private theorem n6400_0_0j2 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t2
private theorem n6400_0_0j3 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t3
private theorem n6400_0_0j5 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t5
private theorem n6400_0_0j6 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6400_0_0v (fun _ => activeSpan130) n6400_0_0t6
private theorem n6400_0_0j7 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t7
private theorem n6400_0_0j8 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t8
private theorem n6400_0_0j9 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6400_0_0v (by simp) n6400_0_0t9
private theorem n6400_0_0j4 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6400_valid endpointValue6401_valid endpointPass6400_4
private theorem n6400_0_0j10 : SpanFeatureComponent (atomOwner ⟨6400,by decide⟩) 130 (⟨92294993,141557760,by decide,by decide⟩ : ℚ) (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6400_valid endpointValue6401_valid endpointPass6400_10
theorem atomReplay6400 : Numerics.SpanFeatureBounds (atomOwner ⟨6400,by decide⟩) (atomSpan ⟨6400,by decide⟩) (atomLeft ⟨6400,by decide⟩) (atomRight ⟨6400,by decide⟩) := by
  have hs : atomSpan ⟨6400,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6400,by decide⟩ = (⟨92294993,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6400,by decide⟩ = (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6400_0_0j0
  · exact n6400_0_0j1
  · exact n6400_0_0j2
  · exact n6400_0_0j3
  · exact n6400_0_0j4
  · exact n6400_0_0j5
  · exact n6400_0_0j6
  · exact n6400_0_0j7
  · exact n6400_0_0j8
  · exact n6400_0_0j9
  · exact n6400_0_0j10
private theorem n6401_0_0j0 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t0
private theorem n6401_0_0j1 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t1
private theorem n6401_0_0j2 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t2
private theorem n6401_0_0j3 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t3
private theorem n6401_0_0j5 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t5
private theorem n6401_0_0j6 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6401_0_0v (fun _ => activeSpan130) n6401_0_0t6
private theorem n6401_0_0j7 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t7
private theorem n6401_0_0j8 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t8
private theorem n6401_0_0j9 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6401_0_0v (by simp) n6401_0_0t9
private theorem n6401_0_0j4 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6401_valid endpointValue6402_valid endpointPass6401_4
private theorem n6401_0_0j10 : SpanFeatureComponent (atomOwner ⟨6401,by decide⟩) 130 (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6401_valid endpointValue6402_valid endpointPass6401_10
theorem atomReplay6401 : Numerics.SpanFeatureBounds (atomOwner ⟨6401,by decide⟩) (atomSpan ⟨6401,by decide⟩) (atomLeft ⟨6401,by decide⟩) (atomRight ⟨6401,by decide⟩) := by
  have hs : atomSpan ⟨6401,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6401,by decide⟩ = (⟨1093882673,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6401,by decide⟩ = (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6401_0_0j0
  · exact n6401_0_0j1
  · exact n6401_0_0j2
  · exact n6401_0_0j3
  · exact n6401_0_0j4
  · exact n6401_0_0j5
  · exact n6401_0_0j6
  · exact n6401_0_0j7
  · exact n6401_0_0j8
  · exact n6401_0_0j9
  · exact n6401_0_0j10
private theorem n6402_0_0j0 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t0
private theorem n6402_0_0j1 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t1
private theorem n6402_0_0j2 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t2
private theorem n6402_0_0j3 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t3
private theorem n6402_0_0j5 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t5
private theorem n6402_0_0j6 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6402_0_0v (fun _ => activeSpan130) n6402_0_0t6
private theorem n6402_0_0j7 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t7
private theorem n6402_0_0j8 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t8
private theorem n6402_0_0j9 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6402_0_0v (by simp) n6402_0_0t9
private theorem n6402_0_0j4 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6402_valid endpointValue6403_valid endpointPass6402_4
private theorem n6402_0_0j10 : SpanFeatureComponent (atomOwner ⟨6402,by decide⟩) 130 (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6402_valid endpointValue6403_valid endpointPass6402_10
theorem atomReplay6402 : Numerics.SpanFeatureBounds (atomOwner ⟨6402,by decide⟩) (atomSpan ⟨6402,by decide⟩) (atomLeft ⟨6402,by decide⟩) (atomRight ⟨6402,by decide⟩) := by
  have hs : atomSpan ⟨6402,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6402,by decide⟩ = (⟨3691908361,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6402,by decide⟩ = (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6402_0_0j0
  · exact n6402_0_0j1
  · exact n6402_0_0j2
  · exact n6402_0_0j3
  · exact n6402_0_0j4
  · exact n6402_0_0j5
  · exact n6402_0_0j6
  · exact n6402_0_0j7
  · exact n6402_0_0j8
  · exact n6402_0_0j9
  · exact n6402_0_0j10
private theorem n6403_0_0j0 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t0
private theorem n6403_0_0j1 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t1
private theorem n6403_0_0j2 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t2
private theorem n6403_0_0j3 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t3
private theorem n6403_0_0j5 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t5
private theorem n6403_0_0j6 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6403_0_0v (fun _ => activeSpan130) n6403_0_0t6
private theorem n6403_0_0j7 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t7
private theorem n6403_0_0j8 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t8
private theorem n6403_0_0j9 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6403_0_0v (by simp) n6403_0_0t9
private theorem n6403_0_0j4 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6403_valid endpointValue6404_valid endpointPass6403_4
private theorem n6403_0_0j10 : SpanFeatureComponent (atomOwner ⟨6403,by decide⟩) 130 (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) (⟨267073,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6403_valid endpointValue6404_valid endpointPass6403_10
theorem atomReplay6403 : Numerics.SpanFeatureBounds (atomOwner ⟨6403,by decide⟩) (atomSpan ⟨6403,by decide⟩) (atomLeft ⟨6403,by decide⟩) (atomRight ⟨6403,by decide⟩) := by
  have hs : atomSpan ⟨6403,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6403,by decide⟩ = (⟨5907140381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6403,by decide⟩ = (⟨267073,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6403_0_0j0
  · exact n6403_0_0j1
  · exact n6403_0_0j2
  · exact n6403_0_0j3
  · exact n6403_0_0j4
  · exact n6403_0_0j5
  · exact n6403_0_0j6
  · exact n6403_0_0j7
  · exact n6403_0_0j8
  · exact n6403_0_0j9
  · exact n6403_0_0j10
private theorem n6404_0_0j0 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t0
private theorem n6404_0_0j1 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t1
private theorem n6404_0_0j2 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t2
private theorem n6404_0_0j3 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t3
private theorem n6404_0_0j5 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t5
private theorem n6404_0_0j6 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6404_0_0v (fun _ => activeSpan130) n6404_0_0t6
private theorem n6404_0_0j7 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t7
private theorem n6404_0_0j8 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t8
private theorem n6404_0_0j9 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6404_0_0v (by simp) n6404_0_0t9
private theorem n6404_0_0j4 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6404_valid endpointValue6405_valid endpointPass6404_4
private theorem n6404_0_0j10 : SpanFeatureComponent (atomOwner ⟨6404,by decide⟩) 130 (⟨267073,409600,by decide,by decide⟩ : ℚ) (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6404_valid endpointValue6405_valid endpointPass6404_10
theorem atomReplay6404 : Numerics.SpanFeatureBounds (atomOwner ⟨6404,by decide⟩) (atomSpan ⟨6404,by decide⟩) (atomLeft ⟨6404,by decide⟩) (atomRight ⟨6404,by decide⟩) := by
  have hs : atomSpan ⟨6404,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6404,by decide⟩ = (⟨267073,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6404,by decide⟩ = (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6404_0_0j0
  · exact n6404_0_0j1
  · exact n6404_0_0j2
  · exact n6404_0_0j3
  · exact n6404_0_0j4
  · exact n6404_0_0j5
  · exact n6404_0_0j6
  · exact n6404_0_0j7
  · exact n6404_0_0j8
  · exact n6404_0_0j9
  · exact n6404_0_0j10
private theorem n6405_0_0j0 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t0
private theorem n6405_0_0j1 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t1
private theorem n6405_0_0j2 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t2
private theorem n6405_0_0j3 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t3
private theorem n6405_0_0j5 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t5
private theorem n6405_0_0j6 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6405_0_0v (fun _ => activeSpan130) n6405_0_0t6
private theorem n6405_0_0j7 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t7
private theorem n6405_0_0j8 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t8
private theorem n6405_0_0j9 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6405_0_0v (by simp) n6405_0_0t9
private theorem n6405_0_0j4 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6405_valid endpointValue6406_valid endpointPass6405_4
private theorem n6405_0_0j10 : SpanFeatureComponent (atomOwner ⟨6405,by decide⟩) 130 (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6405_valid endpointValue6406_valid endpointPass6405_10
theorem atomReplay6405 : Numerics.SpanFeatureBounds (atomOwner ⟨6405,by decide⟩) (atomSpan ⟨6405,by decide⟩) (atomLeft ⟨6405,by decide⟩) (atomRight ⟨6405,by decide⟩) := by
  have hs : atomSpan ⟨6405,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6405,by decide⟩ = (⟨5907314563,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6405,by decide⟩ = (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6405_0_0j0
  · exact n6405_0_0j1
  · exact n6405_0_0j2
  · exact n6405_0_0j3
  · exact n6405_0_0j4
  · exact n6405_0_0j5
  · exact n6405_0_0j6
  · exact n6405_0_0j7
  · exact n6405_0_0j8
  · exact n6405_0_0j9
  · exact n6405_0_0j10
private theorem n6406_0_0j0 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t0
private theorem n6406_0_0j1 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t1
private theorem n6406_0_0j2 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t2
private theorem n6406_0_0j3 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t3
private theorem n6406_0_0j5 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t5
private theorem n6406_0_0j6 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6406_0_0v (fun _ => activeSpan130) n6406_0_0t6
private theorem n6406_0_0j7 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t7
private theorem n6406_0_0j8 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t8
private theorem n6406_0_0j9 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6406_0_0v (by simp) n6406_0_0t9
private theorem n6406_0_0j4 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6406_valid endpointValue6407_valid endpointPass6406_4
private theorem n6406_0_0j10 : SpanFeatureComponent (atomOwner ⟨6406,by decide⟩) 130 (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6406_valid endpointValue6407_valid endpointPass6406_10
theorem atomReplay6406 : Numerics.SpanFeatureBounds (atomOwner ⟨6406,by decide⟩) (atomSpan ⟨6406,by decide⟩) (atomLeft ⟨6406,by decide⟩) (atomRight ⟨6406,by decide⟩) := by
  have hs : atomSpan ⟨6406,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6406,by decide⟩ = (⟨3692126087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6406,by decide⟩ = (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6406_0_0j0
  · exact n6406_0_0j1
  · exact n6406_0_0j2
  · exact n6406_0_0j3
  · exact n6406_0_0j4
  · exact n6406_0_0j5
  · exact n6406_0_0j6
  · exact n6406_0_0j7
  · exact n6406_0_0j8
  · exact n6406_0_0j9
  · exact n6406_0_0j10
private theorem n6407_0_0j0 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t0
private theorem n6407_0_0j1 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t1
private theorem n6407_0_0j2 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t2
private theorem n6407_0_0j3 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t3
private theorem n6407_0_0j5 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t5
private theorem n6407_0_0j6 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6407_0_0v (fun _ => activeSpan130) n6407_0_0t6
private theorem n6407_0_0j7 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t7
private theorem n6407_0_0j8 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t8
private theorem n6407_0_0j9 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6407_0_0v (by simp) n6407_0_0t9
private theorem n6407_0_0j4 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6407_valid endpointValue6408_valid endpointPass6407_4
private theorem n6407_0_0j10 : SpanFeatureComponent (atomOwner ⟨6407,by decide⟩) 130 (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) (⟨92305879,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6407_valid endpointValue6408_valid endpointPass6407_10
theorem atomReplay6407 : Numerics.SpanFeatureBounds (atomOwner ⟨6407,by decide⟩) (atomSpan ⟨6407,by decide⟩) (atomLeft ⟨6407,by decide⟩) (atomRight ⟨6407,by decide⟩) := by
  have hs : atomSpan ⟨6407,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6407,by decide⟩ = (⟨1093979439,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6407,by decide⟩ = (⟨92305879,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6407_0_0j0
  · exact n6407_0_0j1
  · exact n6407_0_0j2
  · exact n6407_0_0j3
  · exact n6407_0_0j4
  · exact n6407_0_0j5
  · exact n6407_0_0j6
  · exact n6407_0_0j7
  · exact n6407_0_0j8
  · exact n6407_0_0j9
  · exact n6407_0_0j10
private theorem n6408_0_0j0 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t0
private theorem n6408_0_0j1 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t1
private theorem n6408_0_0j2 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t2
private theorem n6408_0_0j3 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t3
private theorem n6408_0_0j5 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t5
private theorem n6408_0_0j6 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6408_0_0v (fun _ => activeSpan130) n6408_0_0t6
private theorem n6408_0_0j7 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t7
private theorem n6408_0_0j8 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t8
private theorem n6408_0_0j9 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6408_0_0v (by simp) n6408_0_0t9
private theorem n6408_0_0j4 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6408_valid endpointValue6409_valid endpointPass6408_4
private theorem n6408_0_0j10 : SpanFeatureComponent (atomOwner ⟨6408,by decide⟩) 130 (⟨92305879,141557760,by decide,by decide⟩ : ℚ) (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6408_valid endpointValue6409_valid endpointPass6408_10
theorem atomReplay6408 : Numerics.SpanFeatureBounds (atomOwner ⟨6408,by decide⟩) (atomSpan ⟨6408,by decide⟩) (atomLeft ⟨6408,by decide⟩) (atomRight ⟨6408,by decide⟩) := by
  have hs : atomSpan ⟨6408,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6408,by decide⟩ = (⟨92305879,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6408,by decide⟩ = (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6408_0_0j0
  · exact n6408_0_0j1
  · exact n6408_0_0j2
  · exact n6408_0_0j3
  · exact n6408_0_0j4
  · exact n6408_0_0j5
  · exact n6408_0_0j6
  · exact n6408_0_0j7
  · exact n6408_0_0j8
  · exact n6408_0_0j9
  · exact n6408_0_0j10
private theorem n6409_0_0j0 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t0
private theorem n6409_0_0j1 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t1
private theorem n6409_0_0j2 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t2
private theorem n6409_0_0j3 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t3
private theorem n6409_0_0j5 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t5
private theorem n6409_0_0j6 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6409_0_0v (fun _ => activeSpan130) n6409_0_0t6
private theorem n6409_0_0j7 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t7
private theorem n6409_0_0j8 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t8
private theorem n6409_0_0j9 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6409_0_0v (by simp) n6409_0_0t9
private theorem n6409_0_0j4 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6409_valid endpointValue6410_valid endpointPass6409_4
private theorem n6409_0_0j10 : SpanFeatureComponent (atomOwner ⟨6409,by decide⟩) 130 (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) (⟨27350699,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6409_valid endpointValue6410_valid endpointPass6409_10
theorem atomReplay6409 : Numerics.SpanFeatureBounds (atomOwner ⟨6409,by decide⟩) (atomSpan ⟨6409,by decide⟩) (atomLeft ⟨6409,by decide⟩) (atomRight ⟨6409,by decide⟩) := by
  have hs : atomSpan ⟨6409,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6409,by decide⟩ = (⟨29538317971,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6409,by decide⟩ = (⟨27350699,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6409_0_0j0
  · exact n6409_0_0j1
  · exact n6409_0_0j2
  · exact n6409_0_0j3
  · exact n6409_0_0j4
  · exact n6409_0_0j5
  · exact n6409_0_0j6
  · exact n6409_0_0j7
  · exact n6409_0_0j8
  · exact n6409_0_0j9
  · exact n6409_0_0j10
private theorem n6410_0_0j0 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t0
private theorem n6410_0_0j1 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t1
private theorem n6410_0_0j2 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t2
private theorem n6410_0_0j3 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t3
private theorem n6410_0_0j5 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t5
private theorem n6410_0_0j6 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6410_0_0v (fun _ => activeSpan130) n6410_0_0t6
private theorem n6410_0_0j7 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t7
private theorem n6410_0_0j8 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t8
private theorem n6410_0_0j9 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6410_0_0v (by simp) n6410_0_0t9
private theorem n6410_0_0j4 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6410_valid endpointValue6411_valid endpointPass6410_4
private theorem n6410_0_0j10 : SpanFeatureComponent (atomOwner ⟨6410,by decide⟩) 130 (⟨27350699,41943040,by decide,by decide⟩ : ℚ) (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6410_valid endpointValue6411_valid endpointPass6410_10
theorem atomReplay6410 : Numerics.SpanFeatureBounds (atomOwner ⟨6410,by decide⟩) (atomSpan ⟨6410,by decide⟩) (atomLeft ⟨6410,by decide⟩) (atomRight ⟨6410,by decide⟩) := by
  have hs : atomSpan ⟨6410,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6410,by decide⟩ = (⟨27350699,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6410,by decide⟩ = (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6410_0_0j0
  · exact n6410_0_0j1
  · exact n6410_0_0j2
  · exact n6410_0_0j3
  · exact n6410_0_0j4
  · exact n6410_0_0j5
  · exact n6410_0_0j6
  · exact n6410_0_0j7
  · exact n6410_0_0j8
  · exact n6410_0_0j9
  · exact n6410_0_0j10
private theorem n6411_0_0j0 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t0
private theorem n6411_0_0j1 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t1
private theorem n6411_0_0j2 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t2
private theorem n6411_0_0j3 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t3
private theorem n6411_0_0j5 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t5
private theorem n6411_0_0j6 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6411_0_0v (fun _ => activeSpan130) n6411_0_0t6
private theorem n6411_0_0j7 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t7
private theorem n6411_0_0j8 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t8
private theorem n6411_0_0j9 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6411_0_0v (by simp) n6411_0_0t9
private theorem n6411_0_0j4 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6411_valid endpointValue6412_valid endpointPass6411_4
private theorem n6411_0_0j10 : SpanFeatureComponent (atomOwner ⟨6411,by decide⟩) 130 (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) (⟨57694589,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6411_valid endpointValue6412_valid endpointPass6411_10
theorem atomReplay6411 : Numerics.SpanFeatureBounds (atomOwner ⟨6411,by decide⟩) (atomSpan ⟨6411,by decide⟩) (atomLeft ⟨6411,by decide⟩) (atomRight ⟨6411,by decide⟩) := by
  have hs : atomSpan ⟨6411,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6411,by decide⟩ = (⟨29539192121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6411,by decide⟩ = (⟨57694589,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6411_0_0j0
  · exact n6411_0_0j1
  · exact n6411_0_0j2
  · exact n6411_0_0j3
  · exact n6411_0_0j4
  · exact n6411_0_0j5
  · exact n6411_0_0j6
  · exact n6411_0_0j7
  · exact n6411_0_0j8
  · exact n6411_0_0j9
  · exact n6411_0_0j10
private theorem n6412_0_0j0 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t0
private theorem n6412_0_0j1 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t1
private theorem n6412_0_0j2 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t2
private theorem n6412_0_0j3 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t3
private theorem n6412_0_0j5 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t5
private theorem n6412_0_0j6 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6412_0_0v (fun _ => activeSpan130) n6412_0_0t6
private theorem n6412_0_0j7 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t7
private theorem n6412_0_0j8 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t8
private theorem n6412_0_0j9 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6412_0_0v (by simp) n6412_0_0t9
private theorem n6412_0_0j4 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6412_valid endpointValue6413_valid endpointPass6412_4
private theorem n6412_0_0j10 : SpanFeatureComponent (atomOwner ⟨6412,by decide⟩) 130 (⟨57694589,88473600,by decide,by decide⟩ : ℚ) (⟨218815313,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6412_valid endpointValue6413_valid endpointPass6412_10
theorem atomReplay6412 : Numerics.SpanFeatureBounds (atomOwner ⟨6412,by decide⟩) (atomSpan ⟨6412,by decide⟩) (atomLeft ⟨6412,by decide⟩) (atomRight ⟨6412,by decide⟩) := by
  have hs : atomSpan ⟨6412,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6412,by decide⟩ = (⟨57694589,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6412,by decide⟩ = (⟨218815313,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6412_0_0j0
  · exact n6412_0_0j1
  · exact n6412_0_0j2
  · exact n6412_0_0j3
  · exact n6412_0_0j4
  · exact n6412_0_0j5
  · exact n6412_0_0j6
  · exact n6412_0_0j7
  · exact n6412_0_0j8
  · exact n6412_0_0j9
  · exact n6412_0_0j10
private theorem n6413_0_0j0 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t0
private theorem n6413_0_0j1 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t1
private theorem n6413_0_0j2 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t2
private theorem n6413_0_0j3 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t3
private theorem n6413_0_0j5 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t5
private theorem n6413_0_0j6 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6413_0_0v (fun _ => activeSpan130) n6413_0_0t6
private theorem n6413_0_0j7 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t7
private theorem n6413_0_0j8 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t8
private theorem n6413_0_0j9 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6413_0_0v (by simp) n6413_0_0t9
private theorem n6413_0_0j4 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6413_valid endpointValue6414_valid endpointPass6413_4
private theorem n6413_0_0j10 : SpanFeatureComponent (atomOwner ⟨6413,by decide⟩) 130 (⟨218815313,335544320,by decide,by decide⟩ : ℚ) (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6413_valid endpointValue6414_valid endpointPass6413_10
theorem atomReplay6413 : Numerics.SpanFeatureBounds (atomOwner ⟨6413,by decide⟩) (atomSpan ⟨6413,by decide⟩) (atomLeft ⟨6413,by decide⟩) (atomRight ⟨6413,by decide⟩) := by
  have hs : atomSpan ⟨6413,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6413,by decide⟩ = (⟨218815313,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6413,by decide⟩ = (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6413_0_0j0
  · exact n6413_0_0j1
  · exact n6413_0_0j2
  · exact n6413_0_0j3
  · exact n6413_0_0j4
  · exact n6413_0_0j5
  · exact n6413_0_0j6
  · exact n6413_0_0j7
  · exact n6413_0_0j8
  · exact n6413_0_0j9
  · exact n6413_0_0j10
private theorem n6414_0_0j0 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t0
private theorem n6414_0_0j1 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t1
private theorem n6414_0_0j2 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t2
private theorem n6414_0_0j3 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t3
private theorem n6414_0_0j5 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t5
private theorem n6414_0_0j6 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6414_0_0v (fun _ => activeSpan130) n6414_0_0t6
private theorem n6414_0_0j7 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t7
private theorem n6414_0_0j8 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t8
private theorem n6414_0_0j9 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6414_0_0v (by simp) n6414_0_0t9
private theorem n6414_0_0j4 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6414_valid endpointValue6415_valid endpointPass6414_4
private theorem n6414_0_0j10 : SpanFeatureComponent (atomOwner ⟨6414,by decide⟩) 130 (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6414_valid endpointValue6415_valid endpointPass6414_10
theorem atomReplay6414 : Numerics.SpanFeatureBounds (atomOwner ⟨6414,by decide⟩) (atomSpan ⟨6414,by decide⟩) (atomLeft ⟨6414,by decide⟩) (atomRight ⟨6414,by decide⟩) := by
  have hs : atomSpan ⟨6414,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6414,by decide⟩ = (⟨3692563147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6414,by decide⟩ = (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6414_0_0j0
  · exact n6414_0_0j1
  · exact n6414_0_0j2
  · exact n6414_0_0j3
  · exact n6414_0_0j4
  · exact n6414_0_0j5
  · exact n6414_0_0j6
  · exact n6414_0_0j7
  · exact n6414_0_0j8
  · exact n6414_0_0j9
  · exact n6414_0_0j10
private theorem n6415_0_0j0 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t0
private theorem n6415_0_0j1 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t1
private theorem n6415_0_0j2 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t2
private theorem n6415_0_0j3 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t3
private theorem n6415_0_0j5 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t5
private theorem n6415_0_0j6 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6415_0_0v (fun _ => activeSpan130) n6415_0_0t6
private theorem n6415_0_0j7 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t7
private theorem n6415_0_0j8 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t8
private theorem n6415_0_0j9 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6415_0_0v (by simp) n6415_0_0t9
private theorem n6415_0_0j4 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6415_valid endpointValue6416_valid endpointPass6415_4
private theorem n6415_0_0j10 : SpanFeatureComponent (atomOwner ⟨6415,by decide⟩) 130 (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) (⟨17095707,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6415_valid endpointValue6416_valid endpointPass6415_10
theorem atomReplay6415 : Numerics.SpanFeatureBounds (atomOwner ⟨6415,by decide⟩) (atomSpan ⟨6415,by decide⟩) (atomLeft ⟨6415,by decide⟩) (atomRight ⟨6415,by decide⟩) := by
  have hs : atomSpan ⟨6415,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6415,by decide⟩ = (⟨1181637733,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6415,by decide⟩ = (⟨17095707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6415_0_0j0
  · exact n6415_0_0j1
  · exact n6415_0_0j2
  · exact n6415_0_0j3
  · exact n6415_0_0j4
  · exact n6415_0_0j5
  · exact n6415_0_0j6
  · exact n6415_0_0j7
  · exact n6415_0_0j8
  · exact n6415_0_0j9
  · exact n6415_0_0j10
private theorem n6416_0_0j0 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t0
private theorem n6416_0_0j1 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t1
private theorem n6416_0_0j2 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t2
private theorem n6416_0_0j3 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t3
private theorem n6416_0_0j5 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t5
private theorem n6416_0_0j6 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6416_0_0v (fun _ => activeSpan130) n6416_0_0t6
private theorem n6416_0_0j7 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t7
private theorem n6416_0_0j8 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t8
private theorem n6416_0_0j9 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6416_0_0v (by simp) n6416_0_0t9
private theorem n6416_0_0j4 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6416_valid endpointValue6417_valid endpointPass6416_4
private theorem n6416_0_0j10 : SpanFeatureComponent (atomOwner ⟨6416,by decide⟩) 130 (⟨17095707,26214400,by decide,by decide⟩ : ℚ) (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6416_valid endpointValue6417_valid endpointPass6416_10
theorem atomReplay6416 : Numerics.SpanFeatureBounds (atomOwner ⟨6416,by decide⟩) (atomSpan ⟨6416,by decide⟩) (atomLeft ⟨6416,by decide⟩) (atomRight ⟨6416,by decide⟩) := by
  have hs : atomSpan ⟨6416,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6416,by decide⟩ = (⟨17095707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6416,by decide⟩ = (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6416_0_0j0
  · exact n6416_0_0j1
  · exact n6416_0_0j2
  · exact n6416_0_0j3
  · exact n6416_0_0j4
  · exact n6416_0_0j5
  · exact n6416_0_0j6
  · exact n6416_0_0j7
  · exact n6416_0_0j8
  · exact n6416_0_0j9
  · exact n6416_0_0j10
private theorem n6417_0_0j0 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t0
private theorem n6417_0_0j1 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t1
private theorem n6417_0_0j2 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t2
private theorem n6417_0_0j3 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t3
private theorem n6417_0_0j5 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t5
private theorem n6417_0_0j6 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6417_0_0v (fun _ => activeSpan130) n6417_0_0t6
private theorem n6417_0_0j7 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t7
private theorem n6417_0_0j8 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t8
private theorem n6417_0_0j9 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6417_0_0v (by simp) n6417_0_0t9
private theorem n6417_0_0j4 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6417_valid endpointValue6418_valid endpointPass6417_4
private theorem n6417_0_0j10 : SpanFeatureComponent (atomOwner ⟨6417,by decide⟩) 130 (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6417_valid endpointValue6418_valid endpointPass6417_10
theorem atomReplay6417 : Numerics.SpanFeatureBounds (atomOwner ⟨6417,by decide⟩) (atomSpan ⟨6417,by decide⟩) (atomLeft ⟨6417,by decide⟩) (atomRight ⟨6417,by decide⟩) := by
  have hs : atomSpan ⟨6417,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6417,by decide⟩ = (⟨29541820283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6417,by decide⟩ = (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6417_0_0j0
  · exact n6417_0_0j1
  · exact n6417_0_0j2
  · exact n6417_0_0j3
  · exact n6417_0_0j4
  · exact n6417_0_0j5
  · exact n6417_0_0j6
  · exact n6417_0_0j7
  · exact n6417_0_0j8
  · exact n6417_0_0j9
  · exact n6417_0_0j10
private theorem n6418_0_0j0 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t0
private theorem n6418_0_0j1 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t1
private theorem n6418_0_0j2 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t2
private theorem n6418_0_0j3 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t3
private theorem n6418_0_0j5 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t5
private theorem n6418_0_0j6 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6418_0_0v (fun _ => activeSpan130) n6418_0_0t6
private theorem n6418_0_0j7 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t7
private theorem n6418_0_0j8 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t8
private theorem n6418_0_0j9 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6418_0_0v (by simp) n6418_0_0t9
private theorem n6418_0_0j4 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6418_valid endpointValue6419_valid endpointPass6418_4
private theorem n6418_0_0j10 : SpanFeatureComponent (atomOwner ⟨6418,by decide⟩) 130 (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6418_valid endpointValue6419_valid endpointPass6418_10
theorem atomReplay6418 : Numerics.SpanFeatureBounds (atomOwner ⟨6418,by decide⟩) (atomSpan ⟨6418,by decide⟩) (atomLeft ⟨6418,by decide⟩) (atomRight ⟨6418,by decide⟩) := by
  have hs : atomSpan ⟨6418,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6418,by decide⟩ = (⟨738556477,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6418,by decide⟩ = (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6418_0_0j0
  · exact n6418_0_0j1
  · exact n6418_0_0j2
  · exact n6418_0_0j3
  · exact n6418_0_0j4
  · exact n6418_0_0j5
  · exact n6418_0_0j6
  · exact n6418_0_0j7
  · exact n6418_0_0j8
  · exact n6418_0_0j9
  · exact n6418_0_0j10
private theorem n6419_0_0j0 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t0
private theorem n6419_0_0j1 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t1
private theorem n6419_0_0j2 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t2
private theorem n6419_0_0j3 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t3
private theorem n6419_0_0j5 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t5
private theorem n6419_0_0j6 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6419_0_0v (fun _ => activeSpan130) n6419_0_0t6
private theorem n6419_0_0j7 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t7
private theorem n6419_0_0j8 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t8
private theorem n6419_0_0j9 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6419_0_0v (by simp) n6419_0_0t9
private theorem n6419_0_0j4 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6419_valid endpointValue6420_valid endpointPass6419_4
private theorem n6419_0_0j10 : SpanFeatureComponent (atomOwner ⟨6419,by decide⟩) 130 (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) (⟨180317,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6419_valid endpointValue6420_valid endpointPass6419_10
theorem atomReplay6419 : Numerics.SpanFeatureBounds (atomOwner ⟨6419,by decide⟩) (atomSpan ⟨6419,by decide⟩) (atomLeft ⟨6419,by decide⟩) (atomRight ⟨6419,by decide⟩) := by
  have hs : atomSpan ⟨6419,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6419,by decide⟩ = (⟨1094174003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6419,by decide⟩ = (⟨180317,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6419_0_0j0
  · exact n6419_0_0j1
  · exact n6419_0_0j2
  · exact n6419_0_0j3
  · exact n6419_0_0j4
  · exact n6419_0_0j5
  · exact n6419_0_0j6
  · exact n6419_0_0j7
  · exact n6419_0_0j8
  · exact n6419_0_0j9
  · exact n6419_0_0j10
private theorem n6420_0_0j0 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t0
private theorem n6420_0_0j1 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t1
private theorem n6420_0_0j2 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t2
private theorem n6420_0_0j3 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t3
private theorem n6420_0_0j5 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t5
private theorem n6420_0_0j6 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6420_0_0v (fun _ => activeSpan130) n6420_0_0t6
private theorem n6420_0_0j7 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t7
private theorem n6420_0_0j8 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t8
private theorem n6420_0_0j9 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6420_0_0v (by simp) n6420_0_0t9
private theorem n6420_0_0j4 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6420_valid endpointValue6421_valid endpointPass6420_4
private theorem n6420_0_0j10 : SpanFeatureComponent (atomOwner ⟨6420,by decide⟩) 130 (⟨180317,276480,by decide,by decide⟩ : ℚ) (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6420_valid endpointValue6421_valid endpointPass6420_10
theorem atomReplay6420 : Numerics.SpanFeatureBounds (atomOwner ⟨6420,by decide⟩) (atomSpan ⟨6420,by decide⟩) (atomLeft ⟨6420,by decide⟩) (atomRight ⟨6420,by decide⟩) := by
  have hs : atomSpan ⟨6420,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6420,by decide⟩ = (⟨180317,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6420,by decide⟩ = (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6420_0_0j0
  · exact n6420_0_0j1
  · exact n6420_0_0j2
  · exact n6420_0_0j3
  · exact n6420_0_0j4
  · exact n6420_0_0j5
  · exact n6420_0_0j6
  · exact n6420_0_0j7
  · exact n6420_0_0j8
  · exact n6420_0_0j9
  · exact n6420_0_0j10
private theorem n6421_0_0j0 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t0
private theorem n6421_0_0j1 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t1
private theorem n6421_0_0j2 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t2
private theorem n6421_0_0j3 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t3
private theorem n6421_0_0j5 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t5
private theorem n6421_0_0j6 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6421_0_0v (fun _ => activeSpan130) n6421_0_0t6
private theorem n6421_0_0j7 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t7
private theorem n6421_0_0j8 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t8
private theorem n6421_0_0j9 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6421_0_0v (by simp) n6421_0_0t9
private theorem n6421_0_0j4 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6421_valid endpointValue6422_valid endpointPass6421_4
private theorem n6421_0_0j10 : SpanFeatureComponent (atomOwner ⟨6421,by decide⟩) 130 (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) (⟨136777853,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6421_valid endpointValue6422_valid endpointPass6421_10
theorem atomReplay6421 : Numerics.SpanFeatureBounds (atomOwner ⟨6421,by decide⟩) (atomSpan ⟨6421,by decide⟩) (atomLeft ⟨6421,by decide⟩) (atomRight ⟨6421,by decide⟩) := by
  have hs : atomSpan ⟨6421,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6421,by decide⟩ = (⟨29543576671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6421,by decide⟩ = (⟨136777853,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6421_0_0j0
  · exact n6421_0_0j1
  · exact n6421_0_0j2
  · exact n6421_0_0j3
  · exact n6421_0_0j4
  · exact n6421_0_0j5
  · exact n6421_0_0j6
  · exact n6421_0_0j7
  · exact n6421_0_0j8
  · exact n6421_0_0j9
  · exact n6421_0_0j10
private theorem n6422_0_0j0 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t0
private theorem n6422_0_0j1 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t1
private theorem n6422_0_0j2 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t2
private theorem n6422_0_0j3 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t3
private theorem n6422_0_0j5 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t5
private theorem n6422_0_0j6 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6422_0_0v (fun _ => activeSpan130) n6422_0_0t6
private theorem n6422_0_0j7 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t7
private theorem n6422_0_0j8 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t8
private theorem n6422_0_0j9 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6422_0_0v (by simp) n6422_0_0t9
private theorem n6422_0_0j4 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6422_valid endpointValue6423_valid endpointPass6422_4
private theorem n6422_0_0j10 : SpanFeatureComponent (atomOwner ⟨6422,by decide⟩) 130 (⟨136777853,209715200,by decide,by decide⟩ : ℚ) (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6422_valid endpointValue6423_valid endpointPass6422_10
theorem atomReplay6422 : Numerics.SpanFeatureBounds (atomOwner ⟨6422,by decide⟩) (atomSpan ⟨6422,by decide⟩) (atomLeft ⟨6422,by decide⟩) (atomRight ⟨6422,by decide⟩) := by
  have hs : atomSpan ⟨6422,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6422,by decide⟩ = (⟨136777853,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6422,by decide⟩ = (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6422_0_0j0
  · exact n6422_0_0j1
  · exact n6422_0_0j2
  · exact n6422_0_0j3
  · exact n6422_0_0j4
  · exact n6422_0_0j5
  · exact n6422_0_0j6
  · exact n6422_0_0j7
  · exact n6422_0_0j8
  · exact n6422_0_0j9
  · exact n6422_0_0j10
private theorem n6423_0_0j0 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t0
private theorem n6423_0_0j1 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t1
private theorem n6423_0_0j2 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t2
private theorem n6423_0_0j3 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t3
private theorem n6423_0_0j5 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t5
private theorem n6423_0_0j6 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6423_0_0v (fun _ => activeSpan130) n6423_0_0t6
private theorem n6423_0_0j7 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t7
private theorem n6423_0_0j8 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t8
private theorem n6423_0_0j9 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6423_0_0v (by simp) n6423_0_0t9
private theorem n6423_0_0j4 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6423_valid endpointValue6424_valid endpointPass6423_4
private theorem n6423_0_0j10 : SpanFeatureComponent (atomOwner ⟨6423,by decide⟩) 130 (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) (⟨461638999,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6423_valid endpointValue6424_valid endpointPass6423_10
theorem atomReplay6423 : Numerics.SpanFeatureBounds (atomOwner ⟨6423,by decide⟩) (atomSpan ⟨6423,by decide⟩) (atomLeft ⟨6423,by decide⟩) (atomRight ⟨6423,by decide⟩) := by
  have hs : atomSpan ⟨6423,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6423,by decide⟩ = (⟨5908891201,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6423,by decide⟩ = (⟨461638999,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6423_0_0j0
  · exact n6423_0_0j1
  · exact n6423_0_0j2
  · exact n6423_0_0j3
  · exact n6423_0_0j4
  · exact n6423_0_0j5
  · exact n6423_0_0j6
  · exact n6423_0_0j7
  · exact n6423_0_0j8
  · exact n6423_0_0j9
  · exact n6423_0_0j10
private theorem n6424_0_0j0 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t0
private theorem n6424_0_0j1 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t1
private theorem n6424_0_0j2 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t2
private theorem n6424_0_0j3 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t3
private theorem n6424_0_0j5 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t5
private theorem n6424_0_0j6 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6424_0_0v (fun _ => activeSpan130) n6424_0_0t6
private theorem n6424_0_0j7 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t7
private theorem n6424_0_0j8 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t8
private theorem n6424_0_0j9 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6424_0_0v (by simp) n6424_0_0t9
private theorem n6424_0_0j4 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6424_valid endpointValue6425_valid endpointPass6424_4
private theorem n6424_0_0j10 : SpanFeatureComponent (atomOwner ⟨6424,by decide⟩) 130 (⟨461638999,707788800,by decide,by decide⟩ : ℚ) (⟨218854341,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6424_valid endpointValue6425_valid endpointPass6424_10
theorem atomReplay6424 : Numerics.SpanFeatureBounds (atomOwner ⟨6424,by decide⟩) (atomSpan ⟨6424,by decide⟩) (atomLeft ⟨6424,by decide⟩) (atomRight ⟨6424,by decide⟩) := by
  have hs : atomSpan ⟨6424,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6424,by decide⟩ = (⟨461638999,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6424,by decide⟩ = (⟨218854341,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6424_0_0j0
  · exact n6424_0_0j1
  · exact n6424_0_0j2
  · exact n6424_0_0j3
  · exact n6424_0_0j4
  · exact n6424_0_0j5
  · exact n6424_0_0j6
  · exact n6424_0_0j7
  · exact n6424_0_0j8
  · exact n6424_0_0j9
  · exact n6424_0_0j10
private theorem n6425_0_0j0 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t0
private theorem n6425_0_0j1 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t1
private theorem n6425_0_0j2 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t2
private theorem n6425_0_0j3 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t3
private theorem n6425_0_0j5 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t5
private theorem n6425_0_0j6 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6425_0_0v (fun _ => activeSpan130) n6425_0_0t6
private theorem n6425_0_0j7 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t7
private theorem n6425_0_0j8 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t8
private theorem n6425_0_0j9 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6425_0_0v (by simp) n6425_0_0t9
private theorem n6425_0_0j4 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6425_valid endpointValue6426_valid endpointPass6425_4
private theorem n6425_0_0j10 : SpanFeatureComponent (atomOwner ⟨6425,by decide⟩) 130 (⟨218854341,335544320,by decide,by decide⟩ : ℚ) (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6425_valid endpointValue6426_valid endpointPass6425_10
theorem atomReplay6425 : Numerics.SpanFeatureBounds (atomOwner ⟨6425,by decide⟩) (atomSpan ⟨6425,by decide⟩) (atomLeft ⟨6425,by decide⟩) (atomRight ⟨6425,by decide⟩) := by
  have hs : atomSpan ⟨6425,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6425,by decide⟩ = (⟨218854341,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6425,by decide⟩ = (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6425_0_0j0
  · exact n6425_0_0j1
  · exact n6425_0_0j2
  · exact n6425_0_0j3
  · exact n6425_0_0j4
  · exact n6425_0_0j5
  · exact n6425_0_0j6
  · exact n6425_0_0j7
  · exact n6425_0_0j8
  · exact n6425_0_0j9
  · exact n6425_0_0j10
private theorem n6426_0_0j0 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t0
private theorem n6426_0_0j1 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t1
private theorem n6426_0_0j2 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t2
private theorem n6426_0_0j3 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t3
private theorem n6426_0_0j5 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t5
private theorem n6426_0_0j6 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6426_0_0v (fun _ => activeSpan130) n6426_0_0t6
private theorem n6426_0_0j7 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t7
private theorem n6426_0_0j8 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t8
private theorem n6426_0_0j9 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6426_0_0v (by simp) n6426_0_0t9
private theorem n6426_0_0j4 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6426_valid endpointValue6427_valid endpointPass6426_4
private theorem n6426_0_0j10 : SpanFeatureComponent (atomOwner ⟨6426,by decide⟩) 130 (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6426_valid endpointValue6427_valid endpointPass6426_10
theorem atomReplay6426 : Numerics.SpanFeatureBounds (atomOwner ⟨6426,by decide⟩) (atomSpan ⟨6426,by decide⟩) (atomLeft ⟨6426,by decide⟩) (atomRight ⟨6426,by decide⟩) := by
  have hs : atomSpan ⟨6426,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6426,by decide⟩ = (⟨3693222037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6426,by decide⟩ = (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6426_0_0j0
  · exact n6426_0_0j1
  · exact n6426_0_0j2
  · exact n6426_0_0j3
  · exact n6426_0_0j4
  · exact n6426_0_0j5
  · exact n6426_0_0j6
  · exact n6426_0_0j7
  · exact n6426_0_0j8
  · exact n6426_0_0j9
  · exact n6426_0_0j10
private theorem n6427_0_0j0 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t0
private theorem n6427_0_0j1 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t1
private theorem n6427_0_0j2 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t2
private theorem n6427_0_0j3 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t3
private theorem n6427_0_0j5 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t5
private theorem n6427_0_0j6 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6427_0_0v (fun _ => activeSpan130) n6427_0_0t6
private theorem n6427_0_0j7 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t7
private theorem n6427_0_0j8 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t8
private theorem n6427_0_0j9 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6427_0_0v (by simp) n6427_0_0t9
private theorem n6427_0_0j4 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6427_valid endpointValue6428_valid endpointPass6427_4
private theorem n6427_0_0j10 : SpanFeatureComponent (atomOwner ⟨6427,by decide⟩) 130 (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) (⟨427469,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6427_valid endpointValue6428_valid endpointPass6427_10
theorem atomReplay6427 : Numerics.SpanFeatureBounds (atomOwner ⟨6427,by decide⟩) (atomSpan ⟨6427,by decide⟩) (atomLeft ⟨6427,by decide⟩) (atomRight ⟨6427,by decide⟩) := by
  have hs : atomSpan ⟨6427,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6427,by decide⟩ = (⟨29546216713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6427,by decide⟩ = (⟨427469,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6427_0_0j0
  · exact n6427_0_0j1
  · exact n6427_0_0j2
  · exact n6427_0_0j3
  · exact n6427_0_0j4
  · exact n6427_0_0j5
  · exact n6427_0_0j6
  · exact n6427_0_0j7
  · exact n6427_0_0j8
  · exact n6427_0_0j9
  · exact n6427_0_0j10
private theorem n6428_0_0j0 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t0
private theorem n6428_0_0j1 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t1
private theorem n6428_0_0j2 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t2
private theorem n6428_0_0j3 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t3
private theorem n6428_0_0j5 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t5
private theorem n6428_0_0j6 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6428_0_0v (fun _ => activeSpan130) n6428_0_0t6
private theorem n6428_0_0j7 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t7
private theorem n6428_0_0j8 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t8
private theorem n6428_0_0j9 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6428_0_0v (by simp) n6428_0_0t9
private theorem n6428_0_0j4 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6428_valid endpointValue6429_valid endpointPass6428_4
private theorem n6428_0_0j10 : SpanFeatureComponent (atomOwner ⟨6428,by decide⟩) 130 (⟨427469,655360,by decide,by decide⟩ : ℚ) (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6428_valid endpointValue6429_valid endpointPass6428_10
theorem atomReplay6428 : Numerics.SpanFeatureBounds (atomOwner ⟨6428,by decide⟩) (atomSpan ⟨6428,by decide⟩) (atomLeft ⟨6428,by decide⟩) (atomRight ⟨6428,by decide⟩) := by
  have hs : atomSpan ⟨6428,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6428,by decide⟩ = (⟨427469,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6428,by decide⟩ = (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6428_0_0j0
  · exact n6428_0_0j1
  · exact n6428_0_0j2
  · exact n6428_0_0j3
  · exact n6428_0_0j4
  · exact n6428_0_0j5
  · exact n6428_0_0j6
  · exact n6428_0_0j7
  · exact n6428_0_0j8
  · exact n6428_0_0j9
  · exact n6428_0_0j10
private theorem n6429_0_0j0 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t0
private theorem n6429_0_0j1 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t1
private theorem n6429_0_0j2 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t2
private theorem n6429_0_0j3 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t3
private theorem n6429_0_0j5 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t5
private theorem n6429_0_0j6 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6429_0_0v (fun _ => activeSpan130) n6429_0_0t6
private theorem n6429_0_0j7 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t7
private theorem n6429_0_0j8 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t8
private theorem n6429_0_0j9 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6429_0_0v (by simp) n6429_0_0t9
private theorem n6429_0_0j4 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6429_valid endpointValue6430_valid endpointPass6429_4
private theorem n6429_0_0j10 : SpanFeatureComponent (atomOwner ⟨6429,by decide⟩) 130 (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6429_valid endpointValue6430_valid endpointPass6429_10
theorem atomReplay6429 : Numerics.SpanFeatureBounds (atomOwner ⟨6429,by decide⟩) (atomSpan ⟨6429,by decide⟩) (atomLeft ⟨6429,by decide⟩) (atomRight ⟨6429,by decide⟩) := by
  have hs : atomSpan ⟨6429,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6429,by decide⟩ = (⟨29547097991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6429,by decide⟩ = (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6429_0_0j0
  · exact n6429_0_0j1
  · exact n6429_0_0j2
  · exact n6429_0_0j3
  · exact n6429_0_0j4
  · exact n6429_0_0j5
  · exact n6429_0_0j6
  · exact n6429_0_0j7
  · exact n6429_0_0j8
  · exact n6429_0_0j9
  · exact n6429_0_0j10
private theorem n6430_0_0j0 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t0
private theorem n6430_0_0j1 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t1
private theorem n6430_0_0j2 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t2
private theorem n6430_0_0j3 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t3
private theorem n6430_0_0j5 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t5
private theorem n6430_0_0j6 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6430_0_0v (fun _ => activeSpan130) n6430_0_0t6
private theorem n6430_0_0j7 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t7
private theorem n6430_0_0j8 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t8
private theorem n6430_0_0j9 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6430_0_0v (by simp) n6430_0_0t9
private theorem n6430_0_0j4 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6430_valid endpointValue6431_valid endpointPass6430_4
private theorem n6430_0_0j10 : SpanFeatureComponent (atomOwner ⟨6430,by decide⟩) 130 (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6430_valid endpointValue6431_valid endpointPass6430_10
theorem atomReplay6430 : Numerics.SpanFeatureBounds (atomOwner ⟨6430,by decide⟩) (atomSpan ⟨6430,by decide⟩) (atomLeft ⟨6430,by decide⟩) (atomRight ⟨6430,by decide⟩) := by
  have hs : atomSpan ⟨6430,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6430,by decide⟩ = (⟨738688471,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6430,by decide⟩ = (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6430_0_0j0
  · exact n6430_0_0j1
  · exact n6430_0_0j2
  · exact n6430_0_0j3
  · exact n6430_0_0j4
  · exact n6430_0_0j5
  · exact n6430_0_0j6
  · exact n6430_0_0j7
  · exact n6430_0_0j8
  · exact n6430_0_0j9
  · exact n6430_0_0j10
private theorem n6431_0_0j0 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t0
private theorem n6431_0_0j1 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t1
private theorem n6431_0_0j2 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t2
private theorem n6431_0_0j3 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t3
private theorem n6431_0_0j5 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t5
private theorem n6431_0_0j6 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6431_0_0v (fun _ => activeSpan130) n6431_0_0t6
private theorem n6431_0_0j7 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t7
private theorem n6431_0_0j8 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t8
private theorem n6431_0_0j9 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6431_0_0v (by simp) n6431_0_0t9
private theorem n6431_0_0j4 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6431_valid endpointValue6432_valid endpointPass6431_4
private theorem n6431_0_0j10 : SpanFeatureComponent (atomOwner ⟨6431,by decide⟩) 130 (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) (⟨461694077,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6431_valid endpointValue6432_valid endpointPass6431_10
theorem atomReplay6431 : Numerics.SpanFeatureBounds (atomOwner ⟨6431,by decide⟩) (atomSpan ⟨6431,by decide⟩) (atomLeft ⟨6431,by decide⟩) (atomRight ⟨6431,by decide⟩) := by
  have hs : atomSpan ⟨6431,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6431,by decide⟩ = (⟨1094369623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6431,by decide⟩ = (⟨461694077,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6431_0_0j0
  · exact n6431_0_0j1
  · exact n6431_0_0j2
  · exact n6431_0_0j3
  · exact n6431_0_0j4
  · exact n6431_0_0j5
  · exact n6431_0_0j6
  · exact n6431_0_0j7
  · exact n6431_0_0j8
  · exact n6431_0_0j9
  · exact n6431_0_0j10

theorem replayPart200 : CoversIndices AtomReplayed 6400 6432 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6400 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6400
  · intro h
    exact atomReplay6401
  · intro h
    exact atomReplay6402
  · intro h
    exact atomReplay6403
  · intro h
    exact atomReplay6404
  · intro h
    exact atomReplay6405
  · intro h
    exact atomReplay6406
  · intro h
    exact atomReplay6407
  · intro h
    exact atomReplay6408
  · intro h
    exact atomReplay6409
  · intro h
    exact atomReplay6410
  · intro h
    exact atomReplay6411
  · intro h
    exact atomReplay6412
  · intro h
    exact atomReplay6413
  · intro h
    exact atomReplay6414
  · intro h
    exact atomReplay6415
  · intro h
    exact atomReplay6416
  · intro h
    exact atomReplay6417
  · intro h
    exact atomReplay6418
  · intro h
    exact atomReplay6419
  · intro h
    exact atomReplay6420
  · intro h
    exact atomReplay6421
  · intro h
    exact atomReplay6422
  · intro h
    exact atomReplay6423
  · intro h
    exact atomReplay6424
  · intro h
    exact atomReplay6425
  · intro h
    exact atomReplay6426
  · intro h
    exact atomReplay6427
  · intro h
    exact atomReplay6428
  · intro h
    exact atomReplay6429
  · intro h
    exact atomReplay6430
  · intro h
    exact atomReplay6431
end Frankl.CertificateFeature
