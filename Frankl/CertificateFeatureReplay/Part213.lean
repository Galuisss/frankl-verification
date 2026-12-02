import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part213
import Frankl.CertificateFeatureReplay.Part211
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6816_0_0j0 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t0
private theorem n6816_0_0j1 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t1
private theorem n6816_0_0j2 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t2
private theorem n6816_0_0j3 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t3
private theorem n6816_0_0j5 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t5
private theorem n6816_0_0j6 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6816_0_0v (fun _ => activeSpan131) n6816_0_0t6
private theorem n6816_0_0j7 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t7
private theorem n6816_0_0j8 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t8
private theorem n6816_0_0j9 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6816_0_0v (by simp) n6816_0_0t9
private theorem n6816_0_0j4 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6816_valid endpointValue6817_valid endpointPass6816_4
private theorem n6816_0_0j10 : SpanFeatureComponent (atomOwner ⟨6816,by decide⟩) 131 (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6816_valid endpointValue6817_valid endpointPass6816_10
theorem atomReplay6816 : Numerics.SpanFeatureBounds (atomOwner ⟨6816,by decide⟩) (atomSpan ⟨6816,by decide⟩) (atomLeft ⟨6816,by decide⟩) (atomRight ⟨6816,by decide⟩) := by
  have hs : atomSpan ⟨6816,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6816,by decide⟩ = (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6816,by decide⟩ = (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6816_0_0j0
  · exact n6816_0_0j1
  · exact n6816_0_0j2
  · exact n6816_0_0j3
  · exact n6816_0_0j4
  · exact n6816_0_0j5
  · exact n6816_0_0j6
  · exact n6816_0_0j7
  · exact n6816_0_0j8
  · exact n6816_0_0j9
  · exact n6816_0_0j10
private theorem n6817_0_0j0 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t0
private theorem n6817_0_0j1 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t1
private theorem n6817_0_0j2 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t2
private theorem n6817_0_0j3 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t3
private theorem n6817_0_0j5 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t5
private theorem n6817_0_0j6 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6817_0_0v (fun _ => activeSpan131) n6817_0_0t6
private theorem n6817_0_0j7 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t7
private theorem n6817_0_0j8 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t8
private theorem n6817_0_0j9 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6817_0_0v (by simp) n6817_0_0t9
private theorem n6817_0_0j4 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6817_valid endpointValue6818_valid endpointPass6817_4
private theorem n6817_0_0j10 : SpanFeatureComponent (atomOwner ⟨6817,by decide⟩) 131 (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6817_valid endpointValue6818_valid endpointPass6817_10
theorem atomReplay6817 : Numerics.SpanFeatureBounds (atomOwner ⟨6817,by decide⟩) (atomSpan ⟨6817,by decide⟩) (atomLeft ⟨6817,by decide⟩) (atomRight ⟨6817,by decide⟩) := by
  have hs : atomSpan ⟨6817,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6817,by decide⟩ = (⟨3710612989,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6817,by decide⟩ = (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6817_0_0j0
  · exact n6817_0_0j1
  · exact n6817_0_0j2
  · exact n6817_0_0j3
  · exact n6817_0_0j4
  · exact n6817_0_0j5
  · exact n6817_0_0j6
  · exact n6817_0_0j7
  · exact n6817_0_0j8
  · exact n6817_0_0j9
  · exact n6817_0_0j10
private theorem n6818_0_0j0 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t0
private theorem n6818_0_0j1 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t1
private theorem n6818_0_0j2 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t2
private theorem n6818_0_0j3 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t3
private theorem n6818_0_0j5 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t5
private theorem n6818_0_0j6 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6818_0_0v (fun _ => activeSpan131) n6818_0_0t6
private theorem n6818_0_0j7 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t7
private theorem n6818_0_0j8 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t8
private theorem n6818_0_0j9 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6818_0_0v (by simp) n6818_0_0t9
private theorem n6818_0_0j4 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6818_valid endpointValue6819_valid endpointPass6818_4
private theorem n6818_0_0j10 : SpanFeatureComponent (atomOwner ⟨6818,by decide⟩) 131 (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) (⟨2147379,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6818_valid endpointValue6819_valid endpointPass6818_10
theorem atomReplay6818 : Numerics.SpanFeatureBounds (atomOwner ⟨6818,by decide⟩) (atomSpan ⟨6818,by decide⟩) (atomLeft ⟨6818,by decide⟩) (atomRight ⟨6818,by decide⟩) := by
  have hs : atomSpan ⟨6818,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6818,by decide⟩ = (⟨29685134809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6818,by decide⟩ = (⟨2147379,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6818_0_0j0
  · exact n6818_0_0j1
  · exact n6818_0_0j2
  · exact n6818_0_0j3
  · exact n6818_0_0j4
  · exact n6818_0_0j5
  · exact n6818_0_0j6
  · exact n6818_0_0j7
  · exact n6818_0_0j8
  · exact n6818_0_0j9
  · exact n6818_0_0j10
private theorem n6819_0_0j0 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t0
private theorem n6819_0_0j1 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t1
private theorem n6819_0_0j2 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t2
private theorem n6819_0_0j3 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t3
private theorem n6819_0_0j5 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t5
private theorem n6819_0_0j6 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6819_0_0v (fun _ => activeSpan131) n6819_0_0t6
private theorem n6819_0_0j7 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t7
private theorem n6819_0_0j8 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t8
private theorem n6819_0_0j9 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6819_0_0v (by simp) n6819_0_0t9
private theorem n6819_0_0j4 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6819_valid endpointValue6820_valid endpointPass6819_4
private theorem n6819_0_0j10 : SpanFeatureComponent (atomOwner ⟨6819,by decide⟩) 131 (⟨2147379,3276800,by decide,by decide⟩ : ℚ) (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6819_valid endpointValue6820_valid endpointPass6819_10
theorem atomReplay6819 : Numerics.SpanFeatureBounds (atomOwner ⟨6819,by decide⟩) (atomSpan ⟨6819,by decide⟩) (atomLeft ⟨6819,by decide⟩) (atomRight ⟨6819,by decide⟩) := by
  have hs : atomSpan ⟨6819,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6819,by decide⟩ = (⟨2147379,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6819,by decide⟩ = (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6819_0_0j0
  · exact n6819_0_0j1
  · exact n6819_0_0j2
  · exact n6819_0_0j3
  · exact n6819_0_0j4
  · exact n6819_0_0j5
  · exact n6819_0_0j6
  · exact n6819_0_0j7
  · exact n6819_0_0j8
  · exact n6819_0_0j9
  · exact n6819_0_0j10
private theorem n6820_0_0j0 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t0
private theorem n6820_0_0j1 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t1
private theorem n6820_0_0j2 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t2
private theorem n6820_0_0j3 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t3
private theorem n6820_0_0j5 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t5
private theorem n6820_0_0j6 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6820_0_0v (fun _ => activeSpan131) n6820_0_0t6
private theorem n6820_0_0j7 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t7
private theorem n6820_0_0j8 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t8
private theorem n6820_0_0j9 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6820_0_0v (by simp) n6820_0_0t9
private theorem n6820_0_0j4 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6820_valid endpointValue6821_valid endpointPass6820_4
private theorem n6820_0_0j10 : SpanFeatureComponent (atomOwner ⟨6820,by decide⟩) 131 (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6820_valid endpointValue6821_valid endpointPass6820_10
theorem atomReplay6820 : Numerics.SpanFeatureBounds (atomOwner ⟨6820,by decide⟩) (atomSpan ⟨6820,by decide⟩) (atomLeft ⟨6820,by decide⟩) (atomRight ⟨6820,by decide⟩) := by
  have hs : atomSpan ⟨6820,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6820,by decide⟩ = (⟨29685601367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6820,by decide⟩ = (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6820_0_0j0
  · exact n6820_0_0j1
  · exact n6820_0_0j2
  · exact n6820_0_0j3
  · exact n6820_0_0j4
  · exact n6820_0_0j5
  · exact n6820_0_0j6
  · exact n6820_0_0j7
  · exact n6820_0_0j8
  · exact n6820_0_0j9
  · exact n6820_0_0j10
private theorem n6821_0_0j0 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t0
private theorem n6821_0_0j1 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t1
private theorem n6821_0_0j2 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t2
private theorem n6821_0_0j3 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t3
private theorem n6821_0_0j5 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t5
private theorem n6821_0_0j6 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6821_0_0v (fun _ => activeSpan131) n6821_0_0t6
private theorem n6821_0_0j7 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t7
private theorem n6821_0_0j8 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t8
private theorem n6821_0_0j9 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6821_0_0v (by simp) n6821_0_0t9
private theorem n6821_0_0j4 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6821_valid endpointValue6822_valid endpointPass6821_4
private theorem n6821_0_0j10 : SpanFeatureComponent (atomOwner ⟨6821,by decide⟩) 131 (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6821_valid endpointValue6822_valid endpointPass6821_10
theorem atomReplay6821 : Numerics.SpanFeatureBounds (atomOwner ⟨6821,by decide⟩) (atomSpan ⟨6821,by decide⟩) (atomLeft ⟨6821,by decide⟩) (atomRight ⟨6821,by decide⟩) := by
  have hs : atomSpan ⟨6821,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6821,by decide⟩ = (⟨3710729627,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6821,by decide⟩ = (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6821_0_0j0
  · exact n6821_0_0j1
  · exact n6821_0_0j2
  · exact n6821_0_0j3
  · exact n6821_0_0j4
  · exact n6821_0_0j5
  · exact n6821_0_0j6
  · exact n6821_0_0j7
  · exact n6821_0_0j8
  · exact n6821_0_0j9
  · exact n6821_0_0j10
private theorem n6822_0_0j0 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t0
private theorem n6822_0_0j1 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t1
private theorem n6822_0_0j2 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t2
private theorem n6822_0_0j3 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t3
private theorem n6822_0_0j5 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t5
private theorem n6822_0_0j6 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6822_0_0v (fun _ => activeSpan131) n6822_0_0t6
private theorem n6822_0_0j7 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t7
private theorem n6822_0_0j8 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t8
private theorem n6822_0_0j9 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6822_0_0v (by simp) n6822_0_0t9
private theorem n6822_0_0j4 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6822_valid endpointValue6823_valid endpointPass6822_4
private theorem n6822_0_0j10 : SpanFeatureComponent (atomOwner ⟨6822,by decide⟩) 131 (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) (⟨463848641,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6822_valid endpointValue6823_valid endpointPass6822_10
theorem atomReplay6822 : Numerics.SpanFeatureBounds (atomOwner ⟨6822,by decide⟩) (atomSpan ⟨6822,by decide⟩) (atomLeft ⟨6822,by decide⟩) (atomRight ⟨6822,by decide⟩) := by
  have hs : atomSpan ⟨6822,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6822,by decide⟩ = (⟨1099484231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6822,by decide⟩ = (⟨463848641,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6822_0_0j0
  · exact n6822_0_0j1
  · exact n6822_0_0j2
  · exact n6822_0_0j3
  · exact n6822_0_0j4
  · exact n6822_0_0j5
  · exact n6822_0_0j6
  · exact n6822_0_0j7
  · exact n6822_0_0j8
  · exact n6822_0_0j9
  · exact n6822_0_0j10
private theorem n6823_0_0j0 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t0
private theorem n6823_0_0j1 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t1
private theorem n6823_0_0j2 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t2
private theorem n6823_0_0j3 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t3
private theorem n6823_0_0j5 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t5
private theorem n6823_0_0j6 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6823_0_0v (fun _ => activeSpan131) n6823_0_0t6
private theorem n6823_0_0j7 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t7
private theorem n6823_0_0j8 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t8
private theorem n6823_0_0j9 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6823_0_0v (by simp) n6823_0_0t9
private theorem n6823_0_0j4 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6823_valid endpointValue6824_valid endpointPass6823_4
private theorem n6823_0_0j10 : SpanFeatureComponent (atomOwner ⟨6823,by decide⟩) 131 (⟨463848641,707788800,by decide,by decide⟩ : ℚ) (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6823_valid endpointValue6824_valid endpointPass6823_10
theorem atomReplay6823 : Numerics.SpanFeatureBounds (atomOwner ⟨6823,by decide⟩) (atomSpan ⟨6823,by decide⟩) (atomLeft ⟨6823,by decide⟩) (atomRight ⟨6823,by decide⟩) := by
  have hs : atomSpan ⟨6823,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6823,by decide⟩ = (⟨463848641,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6823,by decide⟩ = (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6823_0_0j0
  · exact n6823_0_0j1
  · exact n6823_0_0j2
  · exact n6823_0_0j3
  · exact n6823_0_0j4
  · exact n6823_0_0j5
  · exact n6823_0_0j6
  · exact n6823_0_0j7
  · exact n6823_0_0j8
  · exact n6823_0_0j9
  · exact n6823_0_0j10
private theorem n6824_0_0j0 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t0
private theorem n6824_0_0j1 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t1
private theorem n6824_0_0j2 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t2
private theorem n6824_0_0j3 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t3
private theorem n6824_0_0j5 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t5
private theorem n6824_0_0j6 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6824_0_0v (fun _ => activeSpan131) n6824_0_0t6
private theorem n6824_0_0j7 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t7
private theorem n6824_0_0j8 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t8
private theorem n6824_0_0j9 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6824_0_0v (by simp) n6824_0_0t9
private theorem n6824_0_0j4 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6824_valid endpointValue6825_valid endpointPass6824_4
private theorem n6824_0_0j10 : SpanFeatureComponent (atomOwner ⟨6824,by decide⟩) 131 (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) (⟨137438867,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6824_valid endpointValue6825_valid endpointPass6824_10
theorem atomReplay6824 : Numerics.SpanFeatureBounds (atomOwner ⟨6824,by decide⟩) (atomSpan ⟨6824,by decide⟩) (atomLeft ⟨6824,by decide⟩) (atomRight ⟨6824,by decide⟩) := by
  have hs : atomSpan ⟨6824,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6824,by decide⟩ = (⟨29686553371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6824,by decide⟩ = (⟨137438867,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6824_0_0j0
  · exact n6824_0_0j1
  · exact n6824_0_0j2
  · exact n6824_0_0j3
  · exact n6824_0_0j4
  · exact n6824_0_0j5
  · exact n6824_0_0j6
  · exact n6824_0_0j7
  · exact n6824_0_0j8
  · exact n6824_0_0j9
  · exact n6824_0_0j10
private theorem n6825_0_0j0 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t0
private theorem n6825_0_0j1 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t1
private theorem n6825_0_0j2 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t2
private theorem n6825_0_0j3 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t3
private theorem n6825_0_0j5 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t5
private theorem n6825_0_0j6 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6825_0_0v (fun _ => activeSpan131) n6825_0_0t6
private theorem n6825_0_0j7 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t7
private theorem n6825_0_0j8 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t8
private theorem n6825_0_0j9 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6825_0_0v (by simp) n6825_0_0t9
private theorem n6825_0_0j4 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6825_valid endpointValue6826_valid endpointPass6825_4
private theorem n6825_0_0j10 : SpanFeatureComponent (atomOwner ⟨6825,by decide⟩) 131 (⟨137438867,209715200,by decide,by decide⟩ : ℚ) (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6825_valid endpointValue6826_valid endpointPass6825_10
theorem atomReplay6825 : Numerics.SpanFeatureBounds (atomOwner ⟨6825,by decide⟩) (atomSpan ⟨6825,by decide⟩) (atomLeft ⟨6825,by decide⟩) (atomRight ⟨6825,by decide⟩) := by
  have hs : atomSpan ⟨6825,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6825,by decide⟩ = (⟨137438867,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6825,by decide⟩ = (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6825_0_0j0
  · exact n6825_0_0j1
  · exact n6825_0_0j2
  · exact n6825_0_0j3
  · exact n6825_0_0j4
  · exact n6825_0_0j5
  · exact n6825_0_0j6
  · exact n6825_0_0j7
  · exact n6825_0_0j8
  · exact n6825_0_0j9
  · exact n6825_0_0j10
private theorem n6826_0_0j0 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t0
private theorem n6826_0_0j1 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t1
private theorem n6826_0_0j2 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t2
private theorem n6826_0_0j3 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t3
private theorem n6826_0_0j5 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t5
private theorem n6826_0_0j6 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6826_0_0v (fun _ => activeSpan131) n6826_0_0t6
private theorem n6826_0_0j7 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t7
private theorem n6826_0_0j8 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t8
private theorem n6826_0_0j9 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6826_0_0v (by simp) n6826_0_0t9
private theorem n6826_0_0j4 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6826_valid endpointValue6827_valid endpointPass6826_4
private theorem n6826_0_0j10 : SpanFeatureComponent (atomOwner ⟨6826,by decide⟩) 131 (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) (⟨3539,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6826_valid endpointValue6827_valid endpointPass6826_10
theorem atomReplay6826 : Numerics.SpanFeatureBounds (atomOwner ⟨6826,by decide⟩) (atomSpan ⟨6826,by decide⟩) (atomLeft ⟨6826,by decide⟩) (atomRight ⟨6826,by decide⟩) := by
  have hs : atomSpan ⟨6826,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6826,by decide⟩ = (⟨29687038721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6826,by decide⟩ = (⟨3539,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6826_0_0j0
  · exact n6826_0_0j1
  · exact n6826_0_0j2
  · exact n6826_0_0j3
  · exact n6826_0_0j4
  · exact n6826_0_0j5
  · exact n6826_0_0j6
  · exact n6826_0_0j7
  · exact n6826_0_0j8
  · exact n6826_0_0j9
  · exact n6826_0_0j10
private theorem n6827_0_0j0 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t0
private theorem n6827_0_0j1 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t1
private theorem n6827_0_0j2 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t2
private theorem n6827_0_0j3 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t3
private theorem n6827_0_0j5 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t5
private theorem n6827_0_0j6 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6827_0_0v (fun _ => activeSpan131) n6827_0_0t6
private theorem n6827_0_0j7 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t7
private theorem n6827_0_0j8 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t8
private theorem n6827_0_0j9 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6827_0_0v (by simp) n6827_0_0t9
private theorem n6827_0_0j4 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6827_valid endpointValue6828_valid endpointPass6827_4
private theorem n6827_0_0j10 : SpanFeatureComponent (atomOwner ⟨6827,by decide⟩) 131 (⟨3539,5400,by decide,by decide⟩ : ℚ) (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6827_valid endpointValue6828_valid endpointPass6827_10
theorem atomReplay6827 : Numerics.SpanFeatureBounds (atomOwner ⟨6827,by decide⟩) (atomSpan ⟨6827,by decide⟩) (atomLeft ⟨6827,by decide⟩) (atomRight ⟨6827,by decide⟩) := by
  have hs : atomSpan ⟨6827,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6827,by decide⟩ = (⟨3539,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6827,by decide⟩ = (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6827_0_0j0
  · exact n6827_0_0j1
  · exact n6827_0_0j2
  · exact n6827_0_0j3
  · exact n6827_0_0j4
  · exact n6827_0_0j5
  · exact n6827_0_0j6
  · exact n6827_0_0j7
  · exact n6827_0_0j8
  · exact n6827_0_0j9
  · exact n6827_0_0j10
private theorem n6828_0_0j0 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t0
private theorem n6828_0_0j1 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t1
private theorem n6828_0_0j2 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t2
private theorem n6828_0_0j3 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t3
private theorem n6828_0_0j5 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t5
private theorem n6828_0_0j6 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6828_0_0v (fun _ => activeSpan131) n6828_0_0t6
private theorem n6828_0_0j7 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t7
private theorem n6828_0_0j8 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t8
private theorem n6828_0_0j9 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6828_0_0v (by simp) n6828_0_0t9
private theorem n6828_0_0j4 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6828_valid endpointValue6829_valid endpointPass6828_4
private theorem n6828_0_0j10 : SpanFeatureComponent (atomOwner ⟨6828,by decide⟩) 131 (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6828_valid endpointValue6829_valid endpointPass6828_10
theorem atomReplay6828 : Numerics.SpanFeatureBounds (atomOwner ⟨6828,by decide⟩) (atomSpan ⟨6828,by decide⟩) (atomLeft ⟨6828,by decide⟩) (atomRight ⟨6828,by decide⟩) := by
  have hs : atomSpan ⟨6828,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6828,by decide⟩ = (⟨1099538157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6828,by decide⟩ = (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6828_0_0j0
  · exact n6828_0_0j1
  · exact n6828_0_0j2
  · exact n6828_0_0j3
  · exact n6828_0_0j4
  · exact n6828_0_0j5
  · exact n6828_0_0j6
  · exact n6828_0_0j7
  · exact n6828_0_0j8
  · exact n6828_0_0j9
  · exact n6828_0_0j10
private theorem n6829_0_0j0 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t0
private theorem n6829_0_0j1 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t1
private theorem n6829_0_0j2 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t2
private theorem n6829_0_0j3 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t3
private theorem n6829_0_0j5 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t5
private theorem n6829_0_0j6 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6829_0_0v (fun _ => activeSpan131) n6829_0_0t6
private theorem n6829_0_0j7 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t7
private theorem n6829_0_0j8 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t8
private theorem n6829_0_0j9 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6829_0_0v (by simp) n6829_0_0t9
private theorem n6829_0_0j4 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6829_valid endpointValue6830_valid endpointPass6829_4
private theorem n6829_0_0j10 : SpanFeatureComponent (atomOwner ⟨6829,by decide⟩) 131 (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6829_valid endpointValue6830_valid endpointPass6829_10
theorem atomReplay6829 : Numerics.SpanFeatureBounds (atomOwner ⟨6829,by decide⟩) (atomSpan ⟨6829,by decide⟩) (atomLeft ⟨6829,by decide⟩) (atomRight ⟨6829,by decide⟩) := by
  have hs : atomSpan ⟨6829,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6829,by decide⟩ = (⟨3710972287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6829,by decide⟩ = (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6829_0_0j0
  · exact n6829_0_0j1
  · exact n6829_0_0j2
  · exact n6829_0_0j3
  · exact n6829_0_0j4
  · exact n6829_0_0j5
  · exact n6829_0_0j6
  · exact n6829_0_0j7
  · exact n6829_0_0j8
  · exact n6829_0_0j9
  · exact n6829_0_0j10
private theorem n6830_0_0j0 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t0
private theorem n6830_0_0j1 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t1
private theorem n6830_0_0j2 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t2
private theorem n6830_0_0j3 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t3
private theorem n6830_0_0j5 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t5
private theorem n6830_0_0j6 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6830_0_0v (fun _ => activeSpan131) n6830_0_0t6
private theorem n6830_0_0j7 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t7
private theorem n6830_0_0j8 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t8
private theorem n6830_0_0j9 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6830_0_0v (by simp) n6830_0_0t9
private theorem n6830_0_0j4 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6830_valid endpointValue6831_valid endpointPass6830_4
private theorem n6830_0_0j10 : SpanFeatureComponent (atomOwner ⟨6830,by decide⟩) 131 (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) (⟨17180717,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6830_valid endpointValue6831_valid endpointPass6830_10
theorem atomReplay6830 : Numerics.SpanFeatureBounds (atomOwner ⟨6830,by decide⟩) (atomSpan ⟨6830,by decide⟩) (atomLeft ⟨6830,by decide⟩) (atomRight ⟨6830,by decide⟩) := by
  have hs : atomSpan ⟨6830,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6830,by decide⟩ = (⟨29688027877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6830,by decide⟩ = (⟨17180717,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6830_0_0j0
  · exact n6830_0_0j1
  · exact n6830_0_0j2
  · exact n6830_0_0j3
  · exact n6830_0_0j4
  · exact n6830_0_0j5
  · exact n6830_0_0j6
  · exact n6830_0_0j7
  · exact n6830_0_0j8
  · exact n6830_0_0j9
  · exact n6830_0_0j10
private theorem n6831_0_0j0 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t0
private theorem n6831_0_0j1 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t1
private theorem n6831_0_0j2 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t2
private theorem n6831_0_0j3 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t3
private theorem n6831_0_0j5 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t5
private theorem n6831_0_0j6 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6831_0_0v (fun _ => activeSpan131) n6831_0_0t6
private theorem n6831_0_0j7 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t7
private theorem n6831_0_0j8 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t8
private theorem n6831_0_0j9 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6831_0_0v (by simp) n6831_0_0t9
private theorem n6831_0_0j4 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6831_valid endpointValue6832_valid endpointPass6831_4
private theorem n6831_0_0j10 : SpanFeatureComponent (atomOwner ⟨6831,by decide⟩) 131 (⟨17180717,26214400,by decide,by decide⟩ : ℚ) (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6831_valid endpointValue6832_valid endpointPass6831_10
theorem atomReplay6831 : Numerics.SpanFeatureBounds (atomOwner ⟨6831,by decide⟩) (atomSpan ⟨6831,by decide⟩) (atomLeft ⟨6831,by decide⟩) (atomRight ⟨6831,by decide⟩) := by
  have hs : atomSpan ⟨6831,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6831,by decide⟩ = (⟨17180717,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6831,by decide⟩ = (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6831_0_0j0
  · exact n6831_0_0j1
  · exact n6831_0_0j2
  · exact n6831_0_0j3
  · exact n6831_0_0j4
  · exact n6831_0_0j5
  · exact n6831_0_0j6
  · exact n6831_0_0j7
  · exact n6831_0_0j8
  · exact n6831_0_0j9
  · exact n6831_0_0j10
private theorem n6832_0_0j0 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t0
private theorem n6832_0_0j1 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t1
private theorem n6832_0_0j2 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t2
private theorem n6832_0_0j3 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t3
private theorem n6832_0_0j5 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t5
private theorem n6832_0_0j6 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6832_0_0v (fun _ => activeSpan131) n6832_0_0t6
private theorem n6832_0_0j7 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t7
private theorem n6832_0_0j8 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t8
private theorem n6832_0_0j9 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6832_0_0v (by simp) n6832_0_0t9
private theorem n6832_0_0j4 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6832_valid endpointValue6833_valid endpointPass6832_4
private theorem n6832_0_0j10 : SpanFeatureComponent (atomOwner ⟨6832,by decide⟩) 131 (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6832_valid endpointValue6833_valid endpointPass6832_10
theorem atomReplay6832 : Numerics.SpanFeatureBounds (atomOwner ⟨6832,by decide⟩) (atomSpan ⟨6832,by decide⟩) (atomLeft ⟨6832,by decide⟩) (atomRight ⟨6832,by decide⟩) := by
  have hs : atomSpan ⟨6832,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6832,by decide⟩ = (⟨29688531587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6832,by decide⟩ = (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6832_0_0j0
  · exact n6832_0_0j1
  · exact n6832_0_0j2
  · exact n6832_0_0j3
  · exact n6832_0_0j4
  · exact n6832_0_0j5
  · exact n6832_0_0j6
  · exact n6832_0_0j7
  · exact n6832_0_0j8
  · exact n6832_0_0j9
  · exact n6832_0_0j10
private theorem n6833_0_0j0 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t0
private theorem n6833_0_0j1 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t1
private theorem n6833_0_0j2 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t2
private theorem n6833_0_0j3 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t3
private theorem n6833_0_0j5 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t5
private theorem n6833_0_0j6 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6833_0_0v (fun _ => activeSpan131) n6833_0_0t6
private theorem n6833_0_0j7 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t7
private theorem n6833_0_0j8 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t8
private theorem n6833_0_0j9 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6833_0_0v (by simp) n6833_0_0t9
private theorem n6833_0_0j4 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6833_valid endpointValue6834_valid endpointPass6833_4
private theorem n6833_0_0j10 : SpanFeatureComponent (atomOwner ⟨6833,by decide⟩) 131 (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6833_valid endpointValue6834_valid endpointPass6833_10
theorem atomReplay6833 : Numerics.SpanFeatureBounds (atomOwner ⟨6833,by decide⟩) (atomSpan ⟨6833,by decide⟩) (atomLeft ⟨6833,by decide⟩) (atomRight ⟨6833,by decide⟩) := by
  have hs : atomSpan ⟨6833,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6833,by decide⟩ = (⟨3711098213,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6833,by decide⟩ = (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6833_0_0j0
  · exact n6833_0_0j1
  · exact n6833_0_0j2
  · exact n6833_0_0j3
  · exact n6833_0_0j4
  · exact n6833_0_0j5
  · exact n6833_0_0j6
  · exact n6833_0_0j7
  · exact n6833_0_0j8
  · exact n6833_0_0j9
  · exact n6833_0_0j10
private theorem n6834_0_0j0 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t0
private theorem n6834_0_0j1 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t1
private theorem n6834_0_0j2 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t2
private theorem n6834_0_0j3 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t3
private theorem n6834_0_0j5 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t5
private theorem n6834_0_0j6 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6834_0_0v (fun _ => activeSpan131) n6834_0_0t6
private theorem n6834_0_0j7 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t7
private theorem n6834_0_0j8 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t8
private theorem n6834_0_0j9 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6834_0_0v (by simp) n6834_0_0t9
private theorem n6834_0_0j4 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6834_valid endpointValue6835_valid endpointPass6834_4
private theorem n6834_0_0j10 : SpanFeatureComponent (atomOwner ⟨6834,by decide⟩) 131 (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) (⟨57986911,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6834_valid endpointValue6835_valid endpointPass6834_10
theorem atomReplay6834 : Numerics.SpanFeatureBounds (atomOwner ⟨6834,by decide⟩) (atomSpan ⟨6834,by decide⟩) (atomLeft ⟨6834,by decide⟩) (atomRight ⟨6834,by decide⟩) := by
  have hs : atomSpan ⟨6834,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6834,by decide⟩ = (⟨1099594123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6834,by decide⟩ = (⟨57986911,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6834_0_0j0
  · exact n6834_0_0j1
  · exact n6834_0_0j2
  · exact n6834_0_0j3
  · exact n6834_0_0j4
  · exact n6834_0_0j5
  · exact n6834_0_0j6
  · exact n6834_0_0j7
  · exact n6834_0_0j8
  · exact n6834_0_0j9
  · exact n6834_0_0j10
private theorem n6835_0_0j0 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t0
private theorem n6835_0_0j1 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t1
private theorem n6835_0_0j2 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t2
private theorem n6835_0_0j3 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t3
private theorem n6835_0_0j5 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t5
private theorem n6835_0_0j6 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6835_0_0v (fun _ => activeSpan131) n6835_0_0t6
private theorem n6835_0_0j7 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t7
private theorem n6835_0_0j8 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t8
private theorem n6835_0_0j9 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6835_0_0v (by simp) n6835_0_0t9
private theorem n6835_0_0j4 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6835_valid endpointValue6836_valid endpointPass6835_4
private theorem n6835_0_0j10 : SpanFeatureComponent (atomOwner ⟨6835,by decide⟩) 131 (⟨57986911,88473600,by decide,by decide⟩ : ℚ) (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6835_valid endpointValue6836_valid endpointPass6835_10
theorem atomReplay6835 : Numerics.SpanFeatureBounds (atomOwner ⟨6835,by decide⟩) (atomSpan ⟨6835,by decide⟩) (atomLeft ⟨6835,by decide⟩) (atomRight ⟨6835,by decide⟩) := by
  have hs : atomSpan ⟨6835,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6835,by decide⟩ = (⟨57986911,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6835,by decide⟩ = (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6835_0_0j0
  · exact n6835_0_0j1
  · exact n6835_0_0j2
  · exact n6835_0_0j3
  · exact n6835_0_0j4
  · exact n6835_0_0j5
  · exact n6835_0_0j6
  · exact n6835_0_0j7
  · exact n6835_0_0j8
  · exact n6835_0_0j9
  · exact n6835_0_0j10
private theorem n6836_0_0j0 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t0
private theorem n6836_0_0j1 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t1
private theorem n6836_0_0j2 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t2
private theorem n6836_0_0j3 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t3
private theorem n6836_0_0j5 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t5
private theorem n6836_0_0j6 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6836_0_0v (fun _ => activeSpan131) n6836_0_0t6
private theorem n6836_0_0j7 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t7
private theorem n6836_0_0j8 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t8
private theorem n6836_0_0j9 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6836_0_0v (by simp) n6836_0_0t9
private theorem n6836_0_0j4 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6836_valid endpointValue6837_valid endpointPass6836_4
private theorem n6836_0_0j10 : SpanFeatureComponent (atomOwner ⟨6836,by decide⟩) 131 (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) (⟨137452857,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6836_valid endpointValue6837_valid endpointPass6836_10
theorem atomReplay6836 : Numerics.SpanFeatureBounds (atomOwner ⟨6836,by decide⟩) (atomSpan ⟨6836,by decide⟩) (atomLeft ⟨6836,by decide⟩) (atomRight ⟨6836,by decide⟩) := by
  have hs : atomSpan ⟨6836,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6836,by decide⟩ = (⟨29689557031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6836,by decide⟩ = (⟨137452857,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6836_0_0j0
  · exact n6836_0_0j1
  · exact n6836_0_0j2
  · exact n6836_0_0j3
  · exact n6836_0_0j4
  · exact n6836_0_0j5
  · exact n6836_0_0j6
  · exact n6836_0_0j7
  · exact n6836_0_0j8
  · exact n6836_0_0j9
  · exact n6836_0_0j10
private theorem n6837_0_0j0 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t0
private theorem n6837_0_0j1 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t1
private theorem n6837_0_0j2 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t2
private theorem n6837_0_0j3 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t3
private theorem n6837_0_0j5 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t5
private theorem n6837_0_0j6 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6837_0_0v (fun _ => activeSpan131) n6837_0_0t6
private theorem n6837_0_0j7 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t7
private theorem n6837_0_0j8 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t8
private theorem n6837_0_0j9 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6837_0_0v (by simp) n6837_0_0t9
private theorem n6837_0_0j4 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6837_valid endpointValue6838_valid endpointPass6837_4
private theorem n6837_0_0j10 : SpanFeatureComponent (atomOwner ⟨6837,by decide⟩) 131 (⟨137452857,209715200,by decide,by decide⟩ : ℚ) (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6837_valid endpointValue6838_valid endpointPass6837_10
theorem atomReplay6837 : Numerics.SpanFeatureBounds (atomOwner ⟨6837,by decide⟩) (atomSpan ⟨6837,by decide⟩) (atomLeft ⟨6837,by decide⟩) (atomRight ⟨6837,by decide⟩) := by
  have hs : atomSpan ⟨6837,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6837,by decide⟩ = (⟨137452857,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6837,by decide⟩ = (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6837_0_0j0
  · exact n6837_0_0j1
  · exact n6837_0_0j2
  · exact n6837_0_0j3
  · exact n6837_0_0j4
  · exact n6837_0_0j5
  · exact n6837_0_0j6
  · exact n6837_0_0j7
  · exact n6837_0_0j8
  · exact n6837_0_0j9
  · exact n6837_0_0j10
private theorem n6838_0_0j0 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t0
private theorem n6838_0_0j1 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t1
private theorem n6838_0_0j2 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t2
private theorem n6838_0_0j3 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t3
private theorem n6838_0_0j5 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t5
private theorem n6838_0_0j6 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6838_0_0v (fun _ => activeSpan131) n6838_0_0t6
private theorem n6838_0_0j7 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t7
private theorem n6838_0_0j8 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t8
private theorem n6838_0_0j9 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6838_0_0v (by simp) n6838_0_0t9
private theorem n6838_0_0j4 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6838_valid endpointValue6839_valid endpointPass6838_4
private theorem n6838_0_0j10 : SpanFeatureComponent (atomOwner ⟨6838,by decide⟩) 131 (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) (⟨463911589,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6838_valid endpointValue6839_valid endpointPass6838_10
theorem atomReplay6838 : Numerics.SpanFeatureBounds (atomOwner ⟨6838,by decide⟩) (atomSpan ⟨6838,by decide⟩) (atomLeft ⟨6838,by decide⟩) (atomRight ⟨6838,by decide⟩) := by
  have hs : atomSpan ⟨6838,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6838,by decide⟩ = (⟨29690078669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6838,by decide⟩ = (⟨463911589,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6838_0_0j0
  · exact n6838_0_0j1
  · exact n6838_0_0j2
  · exact n6838_0_0j3
  · exact n6838_0_0j4
  · exact n6838_0_0j5
  · exact n6838_0_0j6
  · exact n6838_0_0j7
  · exact n6838_0_0j8
  · exact n6838_0_0j9
  · exact n6838_0_0j10
private theorem n6839_0_0j0 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t0
private theorem n6839_0_0j1 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t1
private theorem n6839_0_0j2 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t2
private theorem n6839_0_0j3 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t3
private theorem n6839_0_0j5 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t5
private theorem n6839_0_0j6 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6839_0_0v (fun _ => activeSpan131) n6839_0_0t6
private theorem n6839_0_0j7 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t7
private theorem n6839_0_0j8 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t8
private theorem n6839_0_0j9 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6839_0_0v (by simp) n6839_0_0t9
private theorem n6839_0_0j4 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6839_valid endpointValue6840_valid endpointPass6839_4
private theorem n6839_0_0j10 : SpanFeatureComponent (atomOwner ⟨6839,by decide⟩) 131 (⟨463911589,707788800,by decide,by decide⟩ : ℚ) (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6839_valid endpointValue6840_valid endpointPass6839_10
theorem atomReplay6839 : Numerics.SpanFeatureBounds (atomOwner ⟨6839,by decide⟩) (atomSpan ⟨6839,by decide⟩) (atomLeft ⟨6839,by decide⟩) (atomRight ⟨6839,by decide⟩) := by
  have hs : atomSpan ⟨6839,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6839,by decide⟩ = (⟨463911589,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6839,by decide⟩ = (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6839_0_0j0
  · exact n6839_0_0j1
  · exact n6839_0_0j2
  · exact n6839_0_0j3
  · exact n6839_0_0j4
  · exact n6839_0_0j5
  · exact n6839_0_0j6
  · exact n6839_0_0j7
  · exact n6839_0_0j8
  · exact n6839_0_0j9
  · exact n6839_0_0j10
private theorem n6840_0_0j0 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t0
private theorem n6840_0_0j1 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t1
private theorem n6840_0_0j2 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t2
private theorem n6840_0_0j3 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t3
private theorem n6840_0_0j5 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t5
private theorem n6840_0_0j6 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6840_0_0v (fun _ => activeSpan131) n6840_0_0t6
private theorem n6840_0_0j7 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t7
private theorem n6840_0_0j8 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t8
private theorem n6840_0_0j9 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6840_0_0v (by simp) n6840_0_0t9
private theorem n6840_0_0j4 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6840_valid endpointValue6841_valid endpointPass6840_4
private theorem n6840_0_0j10 : SpanFeatureComponent (atomOwner ⟨6840,by decide⟩) 131 (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6840_valid endpointValue6841_valid endpointPass6840_10
theorem atomReplay6840 : Numerics.SpanFeatureBounds (atomOwner ⟨6840,by decide⟩) (atomSpan ⟨6840,by decide⟩) (atomLeft ⟨6840,by decide⟩) (atomRight ⟨6840,by decide⟩) := by
  have hs : atomSpan ⟨6840,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6840,by decide⟩ = (⟨1099652081,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6840,by decide⟩ = (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6840_0_0j0
  · exact n6840_0_0j1
  · exact n6840_0_0j2
  · exact n6840_0_0j3
  · exact n6840_0_0j4
  · exact n6840_0_0j5
  · exact n6840_0_0j6
  · exact n6840_0_0j7
  · exact n6840_0_0j8
  · exact n6840_0_0j9
  · exact n6840_0_0j10
private theorem n6841_0_0j0 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t0
private theorem n6841_0_0j1 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t1
private theorem n6841_0_0j2 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t2
private theorem n6841_0_0j3 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t3
private theorem n6841_0_0j5 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t5
private theorem n6841_0_0j6 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6841_0_0v (fun _ => activeSpan131) n6841_0_0t6
private theorem n6841_0_0j7 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t7
private theorem n6841_0_0j8 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t8
private theorem n6841_0_0j9 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6841_0_0v (by simp) n6841_0_0t9
private theorem n6841_0_0j4 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6841_valid endpointValue6842_valid endpointPass6841_4
private theorem n6841_0_0j10 : SpanFeatureComponent (atomOwner ⟨6841,by decide⟩) 131 (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6841_valid endpointValue6842_valid endpointPass6841_10
theorem atomReplay6841 : Numerics.SpanFeatureBounds (atomOwner ⟨6841,by decide⟩) (atomSpan ⟨6841,by decide⟩) (atomLeft ⟨6841,by decide⟩) (atomRight ⟨6841,by decide⟩) := by
  have hs : atomSpan ⟨6841,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6841,by decide⟩ = (⟨3711359017,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6841,by decide⟩ = (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6841_0_0j0
  · exact n6841_0_0j1
  · exact n6841_0_0j2
  · exact n6841_0_0j3
  · exact n6841_0_0j4
  · exact n6841_0_0j5
  · exact n6841_0_0j6
  · exact n6841_0_0j7
  · exact n6841_0_0j8
  · exact n6841_0_0j9
  · exact n6841_0_0j10
private theorem n6842_0_0j0 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t0
private theorem n6842_0_0j1 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t1
private theorem n6842_0_0j2 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t2
private theorem n6842_0_0j3 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t3
private theorem n6842_0_0j5 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t5
private theorem n6842_0_0j6 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6842_0_0v (fun _ => activeSpan131) n6842_0_0t6
private theorem n6842_0_0j7 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t7
private theorem n6842_0_0j8 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t8
private theorem n6842_0_0j9 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6842_0_0v (by simp) n6842_0_0t9
private theorem n6842_0_0j4 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6842_valid endpointValue6843_valid endpointPass6842_4
private theorem n6842_0_0j10 : SpanFeatureComponent (atomOwner ⟨6842,by decide⟩) 131 (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) (⟨268477,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6842_valid endpointValue6843_valid endpointPass6842_10
theorem atomReplay6842 : Numerics.SpanFeatureBounds (atomOwner ⟨6842,by decide⟩) (atomSpan ⟨6842,by decide⟩) (atomLeft ⟨6842,by decide⟩) (atomRight ⟨6842,by decide⟩) := by
  have hs : atomSpan ⟨6842,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6842,by decide⟩ = (⟨29691139537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6842,by decide⟩ = (⟨268477,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6842_0_0j0
  · exact n6842_0_0j1
  · exact n6842_0_0j2
  · exact n6842_0_0j3
  · exact n6842_0_0j4
  · exact n6842_0_0j5
  · exact n6842_0_0j6
  · exact n6842_0_0j7
  · exact n6842_0_0j8
  · exact n6842_0_0j9
  · exact n6842_0_0j10
private theorem n6843_0_0j0 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t0
private theorem n6843_0_0j1 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t1
private theorem n6843_0_0j2 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t2
private theorem n6843_0_0j3 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t3
private theorem n6843_0_0j5 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t5
private theorem n6843_0_0j6 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6843_0_0v (fun _ => activeSpan131) n6843_0_0t6
private theorem n6843_0_0j7 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t7
private theorem n6843_0_0j8 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t8
private theorem n6843_0_0j9 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6843_0_0v (by simp) n6843_0_0t9
private theorem n6843_0_0j4 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6843_valid endpointValue6844_valid endpointPass6843_4
private theorem n6843_0_0j10 : SpanFeatureComponent (atomOwner ⟨6843,by decide⟩) 131 (⟨268477,409600,by decide,by decide⟩ : ℚ) (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6843_valid endpointValue6844_valid endpointPass6843_10
theorem atomReplay6843 : Numerics.SpanFeatureBounds (atomOwner ⟨6843,by decide⟩) (atomSpan ⟨6843,by decide⟩) (atomLeft ⟨6843,by decide⟩) (atomRight ⟨6843,by decide⟩) := by
  have hs : atomSpan ⟨6843,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6843,by decide⟩ = (⟨268477,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6843,by decide⟩ = (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6843_0_0j0
  · exact n6843_0_0j1
  · exact n6843_0_0j2
  · exact n6843_0_0j3
  · exact n6843_0_0j4
  · exact n6843_0_0j5
  · exact n6843_0_0j6
  · exact n6843_0_0j7
  · exact n6843_0_0j8
  · exact n6843_0_0j9
  · exact n6843_0_0j10
private theorem n6844_0_0j0 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t0
private theorem n6844_0_0j1 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t1
private theorem n6844_0_0j2 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t2
private theorem n6844_0_0j3 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t3
private theorem n6844_0_0j5 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t5
private theorem n6844_0_0j6 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6844_0_0v (fun _ => activeSpan131) n6844_0_0t6
private theorem n6844_0_0j7 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t7
private theorem n6844_0_0j8 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t8
private theorem n6844_0_0j9 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6844_0_0v (by simp) n6844_0_0t9
private theorem n6844_0_0j4 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6844_valid endpointValue6845_valid endpointPass6844_4
private theorem n6844_0_0j10 : SpanFeatureComponent (atomOwner ⟨6844,by decide⟩) 131 (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6844_valid endpointValue6845_valid endpointPass6844_10
theorem atomReplay6844 : Numerics.SpanFeatureBounds (atomOwner ⟨6844,by decide⟩) (atomSpan ⟨6844,by decide⟩) (atomLeft ⟨6844,by decide⟩) (atomRight ⟨6844,by decide⟩) := by
  have hs : atomSpan ⟨6844,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6844,by decide⟩ = (⟨29691678671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6844,by decide⟩ = (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6844_0_0j0
  · exact n6844_0_0j1
  · exact n6844_0_0j2
  · exact n6844_0_0j3
  · exact n6844_0_0j4
  · exact n6844_0_0j5
  · exact n6844_0_0j6
  · exact n6844_0_0j7
  · exact n6844_0_0j8
  · exact n6844_0_0j9
  · exact n6844_0_0j10
private theorem n6845_0_0j0 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t0
private theorem n6845_0_0j1 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t1
private theorem n6845_0_0j2 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t2
private theorem n6845_0_0j3 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t3
private theorem n6845_0_0j5 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t5
private theorem n6845_0_0j6 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6845_0_0v (fun _ => activeSpan131) n6845_0_0t6
private theorem n6845_0_0j7 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t7
private theorem n6845_0_0j8 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t8
private theorem n6845_0_0j9 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6845_0_0v (by simp) n6845_0_0t9
private theorem n6845_0_0j4 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6845_valid endpointValue6846_valid endpointPass6845_4
private theorem n6845_0_0j10 : SpanFeatureComponent (atomOwner ⟨6845,by decide⟩) 131 (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6845_valid endpointValue6846_valid endpointPass6845_10
theorem atomReplay6845 : Numerics.SpanFeatureBounds (atomOwner ⟨6845,by decide⟩) (atomSpan ⟨6845,by decide⟩) (atomLeft ⟨6845,by decide⟩) (atomRight ⟨6845,by decide⟩) := by
  have hs : atomSpan ⟨6845,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6845,by decide⟩ = (⟨3711493799,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6845,by decide⟩ = (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6845_0_0j0
  · exact n6845_0_0j1
  · exact n6845_0_0j2
  · exact n6845_0_0j3
  · exact n6845_0_0j4
  · exact n6845_0_0j5
  · exact n6845_0_0j6
  · exact n6845_0_0j7
  · exact n6845_0_0j8
  · exact n6845_0_0j9
  · exact n6845_0_0j10
private theorem n6846_0_0j0 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t0
private theorem n6846_0_0j1 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t1
private theorem n6846_0_0j2 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t2
private theorem n6846_0_0j3 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t3
private theorem n6846_0_0j5 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t5
private theorem n6846_0_0j6 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6846_0_0v (fun _ => activeSpan131) n6846_0_0t6
private theorem n6846_0_0j7 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t7
private theorem n6846_0_0j8 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t8
private theorem n6846_0_0j9 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6846_0_0v (by simp) n6846_0_0t9
private theorem n6846_0_0j4 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6846_valid endpointValue6847_valid endpointPass6846_4
private theorem n6846_0_0j10 : SpanFeatureComponent (atomOwner ⟨6846,by decide⟩) 131 (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) (⟨463945283,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6846_valid endpointValue6847_valid endpointPass6846_10
theorem atomReplay6846 : Numerics.SpanFeatureBounds (atomOwner ⟨6846,by decide⟩) (atomSpan ⟨6846,by decide⟩) (atomLeft ⟨6846,by decide⟩) (atomRight ⟨6846,by decide⟩) := by
  have hs : atomSpan ⟨6846,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6846,by decide⟩ = (⟨1099711983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6846,by decide⟩ = (⟨463945283,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6846_0_0j0
  · exact n6846_0_0j1
  · exact n6846_0_0j2
  · exact n6846_0_0j3
  · exact n6846_0_0j4
  · exact n6846_0_0j5
  · exact n6846_0_0j6
  · exact n6846_0_0j7
  · exact n6846_0_0j8
  · exact n6846_0_0j9
  · exact n6846_0_0j10
private theorem n6847_0_0j0 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t0
private theorem n6847_0_0j1 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t1
private theorem n6847_0_0j2 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t2
private theorem n6847_0_0j3 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t3
private theorem n6847_0_0j5 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t5
private theorem n6847_0_0j6 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6847_0_0v (fun _ => activeSpan131) n6847_0_0t6
private theorem n6847_0_0j7 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t7
private theorem n6847_0_0j8 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t8
private theorem n6847_0_0j9 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6847_0_0v (by simp) n6847_0_0t9
private theorem n6847_0_0j4 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6847_valid endpointValue6848_valid endpointPass6847_4
private theorem n6847_0_0j10 : SpanFeatureComponent (atomOwner ⟨6847,by decide⟩) 131 (⟨463945283,707788800,by decide,by decide⟩ : ℚ) (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6847_valid endpointValue6848_valid endpointPass6847_10
theorem atomReplay6847 : Numerics.SpanFeatureBounds (atomOwner ⟨6847,by decide⟩) (atomSpan ⟨6847,by decide⟩) (atomLeft ⟨6847,by decide⟩) (atomRight ⟨6847,by decide⟩) := by
  have hs : atomSpan ⟨6847,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6847,by decide⟩ = (⟨463945283,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6847,by decide⟩ = (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6847_0_0j0
  · exact n6847_0_0j1
  · exact n6847_0_0j2
  · exact n6847_0_0j3
  · exact n6847_0_0j4
  · exact n6847_0_0j5
  · exact n6847_0_0j6
  · exact n6847_0_0j7
  · exact n6847_0_0j8
  · exact n6847_0_0j9
  · exact n6847_0_0j10

theorem replayPart213 : CoversIndices AtomReplayed 6816 6848 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6816 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6816
  · intro h
    exact atomReplay6817
  · intro h
    exact atomReplay6818
  · intro h
    exact atomReplay6819
  · intro h
    exact atomReplay6820
  · intro h
    exact atomReplay6821
  · intro h
    exact atomReplay6822
  · intro h
    exact atomReplay6823
  · intro h
    exact atomReplay6824
  · intro h
    exact atomReplay6825
  · intro h
    exact atomReplay6826
  · intro h
    exact atomReplay6827
  · intro h
    exact atomReplay6828
  · intro h
    exact atomReplay6829
  · intro h
    exact atomReplay6830
  · intro h
    exact atomReplay6831
  · intro h
    exact atomReplay6832
  · intro h
    exact atomReplay6833
  · intro h
    exact atomReplay6834
  · intro h
    exact atomReplay6835
  · intro h
    exact atomReplay6836
  · intro h
    exact atomReplay6837
  · intro h
    exact atomReplay6838
  · intro h
    exact atomReplay6839
  · intro h
    exact atomReplay6840
  · intro h
    exact atomReplay6841
  · intro h
    exact atomReplay6842
  · intro h
    exact atomReplay6843
  · intro h
    exact atomReplay6844
  · intro h
    exact atomReplay6845
  · intro h
    exact atomReplay6846
  · intro h
    exact atomReplay6847
end Frankl.CertificateFeature
