import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part212
import Frankl.CertificateFeatureReplay.Part210
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6784_0_0j0 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t0
private theorem n6784_0_0j1 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t1
private theorem n6784_0_0j2 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t2
private theorem n6784_0_0j3 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t3
private theorem n6784_0_0j5 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t5
private theorem n6784_0_0j6 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6784_0_0v (fun _ => activeSpan131) n6784_0_0t6
private theorem n6784_0_0j7 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t7
private theorem n6784_0_0j8 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t8
private theorem n6784_0_0j9 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6784_0_0v (by simp) n6784_0_0t9
private theorem n6784_0_0j4 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6784_valid endpointValue6785_valid endpointPass6784_4
private theorem n6784_0_0j10 : SpanFeatureComponent (atomOwner ⟨6784,by decide⟩) 131 (⟨463679983,707788800,by decide,by decide⟩ : ℚ) (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6784_valid endpointValue6785_valid endpointPass6784_10
theorem atomReplay6784 : Numerics.SpanFeatureBounds (atomOwner ⟨6784,by decide⟩) (atomSpan ⟨6784,by decide⟩) (atomLeft ⟨6784,by decide⟩) (atomRight ⟨6784,by decide⟩) := by
  have hs : atomSpan ⟨6784,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6784,by decide⟩ = (⟨463679983,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6784,by decide⟩ = (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6784_0_0j0
  · exact n6784_0_0j1
  · exact n6784_0_0j2
  · exact n6784_0_0j3
  · exact n6784_0_0j4
  · exact n6784_0_0j5
  · exact n6784_0_0j6
  · exact n6784_0_0j7
  · exact n6784_0_0j8
  · exact n6784_0_0j9
  · exact n6784_0_0j10
private theorem n6785_0_0j0 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t0
private theorem n6785_0_0j1 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t1
private theorem n6785_0_0j2 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t2
private theorem n6785_0_0j3 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t3
private theorem n6785_0_0j5 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t5
private theorem n6785_0_0j6 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6785_0_0v (fun _ => activeSpan131) n6785_0_0t6
private theorem n6785_0_0j7 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t7
private theorem n6785_0_0j8 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t8
private theorem n6785_0_0j9 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6785_0_0v (by simp) n6785_0_0t9
private theorem n6785_0_0j4 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6785_valid endpointValue6786_valid endpointPass6785_4
private theorem n6785_0_0j10 : SpanFeatureComponent (atomOwner ⟨6785,by decide⟩) 131 (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) (⟨2146709,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6785_valid endpointValue6786_valid endpointPass6785_10
theorem atomReplay6785 : Numerics.SpanFeatureBounds (atomOwner ⟨6785,by decide⟩) (atomSpan ⟨6785,by decide⟩) (atomLeft ⟨6785,by decide⟩) (atomRight ⟨6785,by decide⟩) := by
  have hs : atomSpan ⟨6785,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6785,by decide⟩ = (⟨3709476037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6785,by decide⟩ = (⟨2146709,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6785_0_0j0
  · exact n6785_0_0j1
  · exact n6785_0_0j2
  · exact n6785_0_0j3
  · exact n6785_0_0j4
  · exact n6785_0_0j5
  · exact n6785_0_0j6
  · exact n6785_0_0j7
  · exact n6785_0_0j8
  · exact n6785_0_0j9
  · exact n6785_0_0j10
private theorem n6786_0_0j0 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t0
private theorem n6786_0_0j1 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t1
private theorem n6786_0_0j2 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t2
private theorem n6786_0_0j3 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t3
private theorem n6786_0_0j5 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t5
private theorem n6786_0_0j6 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6786_0_0v (fun _ => activeSpan131) n6786_0_0t6
private theorem n6786_0_0j7 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t7
private theorem n6786_0_0j8 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t8
private theorem n6786_0_0j9 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6786_0_0v (by simp) n6786_0_0t9
private theorem n6786_0_0j4 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6786_valid endpointValue6787_valid endpointPass6786_4
private theorem n6786_0_0j10 : SpanFeatureComponent (atomOwner ⟨6786,by decide⟩) 131 (⟨2146709,3276800,by decide,by decide⟩ : ℚ) (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6786_valid endpointValue6787_valid endpointPass6786_10
theorem atomReplay6786 : Numerics.SpanFeatureBounds (atomOwner ⟨6786,by decide⟩) (atomSpan ⟨6786,by decide⟩) (atomLeft ⟨6786,by decide⟩) (atomRight ⟨6786,by decide⟩) := by
  have hs : atomSpan ⟨6786,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6786,by decide⟩ = (⟨2146709,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6786,by decide⟩ = (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6786_0_0j0
  · exact n6786_0_0j1
  · exact n6786_0_0j2
  · exact n6786_0_0j3
  · exact n6786_0_0j4
  · exact n6786_0_0j5
  · exact n6786_0_0j6
  · exact n6786_0_0j7
  · exact n6786_0_0j8
  · exact n6786_0_0j9
  · exact n6786_0_0j10
private theorem n6787_0_0j0 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t0
private theorem n6787_0_0j1 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t1
private theorem n6787_0_0j2 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t2
private theorem n6787_0_0j3 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t3
private theorem n6787_0_0j5 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t5
private theorem n6787_0_0j6 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6787_0_0v (fun _ => activeSpan131) n6787_0_0t6
private theorem n6787_0_0j7 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t7
private theorem n6787_0_0j8 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t8
private theorem n6787_0_0j9 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6787_0_0v (by simp) n6787_0_0t9
private theorem n6787_0_0j4 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6787_valid endpointValue6788_valid endpointPass6787_4
private theorem n6787_0_0j10 : SpanFeatureComponent (atomOwner ⟨6787,by decide⟩) 131 (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) (⟨463698773,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6787_valid endpointValue6788_valid endpointPass6787_10
theorem atomReplay6787 : Numerics.SpanFeatureBounds (atomOwner ⟨6787,by decide⟩) (atomSpan ⟨6787,by decide⟩) (atomLeft ⟨6787,by decide⟩) (atomRight ⟨6787,by decide⟩) := by
  have hs : atomSpan ⟨6787,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6787,by decide⟩ = (⟨3709551203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6787,by decide⟩ = (⟨463698773,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6787_0_0j0
  · exact n6787_0_0j1
  · exact n6787_0_0j2
  · exact n6787_0_0j3
  · exact n6787_0_0j4
  · exact n6787_0_0j5
  · exact n6787_0_0j6
  · exact n6787_0_0j7
  · exact n6787_0_0j8
  · exact n6787_0_0j9
  · exact n6787_0_0j10
private theorem n6788_0_0j0 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t0
private theorem n6788_0_0j1 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t1
private theorem n6788_0_0j2 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t2
private theorem n6788_0_0j3 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t3
private theorem n6788_0_0j5 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t5
private theorem n6788_0_0j6 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6788_0_0v (fun _ => activeSpan131) n6788_0_0t6
private theorem n6788_0_0j7 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t7
private theorem n6788_0_0j8 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t8
private theorem n6788_0_0j9 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6788_0_0v (by simp) n6788_0_0t9
private theorem n6788_0_0j4 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6788_valid endpointValue6789_valid endpointPass6788_4
private theorem n6788_0_0j10 : SpanFeatureComponent (atomOwner ⟨6788,by decide⟩) 131 (⟨463698773,707788800,by decide,by decide⟩ : ℚ) (⟨137393707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6788_valid endpointValue6789_valid endpointPass6788_10
theorem atomReplay6788 : Numerics.SpanFeatureBounds (atomOwner ⟨6788,by decide⟩) (atomSpan ⟨6788,by decide⟩) (atomLeft ⟨6788,by decide⟩) (atomRight ⟨6788,by decide⟩) := by
  have hs : atomSpan ⟨6788,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6788,by decide⟩ = (⟨463698773,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6788,by decide⟩ = (⟨137393707,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6788_0_0j0
  · exact n6788_0_0j1
  · exact n6788_0_0j2
  · exact n6788_0_0j3
  · exact n6788_0_0j4
  · exact n6788_0_0j5
  · exact n6788_0_0j6
  · exact n6788_0_0j7
  · exact n6788_0_0j8
  · exact n6788_0_0j9
  · exact n6788_0_0j10
private theorem n6789_0_0j0 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t0
private theorem n6789_0_0j1 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t1
private theorem n6789_0_0j2 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t2
private theorem n6789_0_0j3 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t3
private theorem n6789_0_0j5 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t5
private theorem n6789_0_0j6 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6789_0_0v (fun _ => activeSpan131) n6789_0_0t6
private theorem n6789_0_0j7 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t7
private theorem n6789_0_0j8 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t8
private theorem n6789_0_0j9 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6789_0_0v (by simp) n6789_0_0t9
private theorem n6789_0_0j4 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6789_valid endpointValue6790_valid endpointPass6789_4
private theorem n6789_0_0j10 : SpanFeatureComponent (atomOwner ⟨6789,by decide⟩) 131 (⟨137393707,209715200,by decide,by decide⟩ : ℚ) (⟨7245451,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6789_valid endpointValue6790_valid endpointPass6789_10
theorem atomReplay6789 : Numerics.SpanFeatureBounds (atomOwner ⟨6789,by decide⟩) (atomSpan ⟨6789,by decide⟩) (atomLeft ⟨6789,by decide⟩) (atomRight ⟨6789,by decide⟩) := by
  have hs : atomSpan ⟨6789,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6789,by decide⟩ = (⟨137393707,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6789,by decide⟩ = (⟨7245451,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6789_0_0j0
  · exact n6789_0_0j1
  · exact n6789_0_0j2
  · exact n6789_0_0j3
  · exact n6789_0_0j4
  · exact n6789_0_0j5
  · exact n6789_0_0j6
  · exact n6789_0_0j7
  · exact n6789_0_0j8
  · exact n6789_0_0j9
  · exact n6789_0_0j10
private theorem n6790_0_0j0 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t0
private theorem n6790_0_0j1 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t1
private theorem n6790_0_0j2 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t2
private theorem n6790_0_0j3 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t3
private theorem n6790_0_0j5 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t5
private theorem n6790_0_0j6 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6790_0_0v (fun _ => activeSpan131) n6790_0_0t6
private theorem n6790_0_0j7 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t7
private theorem n6790_0_0j8 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t8
private theorem n6790_0_0j9 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6790_0_0v (by simp) n6790_0_0t9
private theorem n6790_0_0j4 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6790_valid endpointValue6791_valid endpointPass6790_4
private theorem n6790_0_0j10 : SpanFeatureComponent (atomOwner ⟨6790,by decide⟩) 131 (⟨7245451,11059200,by decide,by decide⟩ : ℚ) (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6790_valid endpointValue6791_valid endpointPass6790_10
theorem atomReplay6790 : Numerics.SpanFeatureBounds (atomOwner ⟨6790,by decide⟩) (atomSpan ⟨6790,by decide⟩) (atomLeft ⟨6790,by decide⟩) (atomRight ⟨6790,by decide⟩) := by
  have hs : atomSpan ⟨6790,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6790,by decide⟩ = (⟨7245451,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6790,by decide⟩ = (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6790_0_0j0
  · exact n6790_0_0j1
  · exact n6790_0_0j2
  · exact n6790_0_0j3
  · exact n6790_0_0j4
  · exact n6790_0_0j5
  · exact n6790_0_0j6
  · exact n6790_0_0j7
  · exact n6790_0_0j8
  · exact n6790_0_0j9
  · exact n6790_0_0j10
private theorem n6791_0_0j0 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t0
private theorem n6791_0_0j1 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t1
private theorem n6791_0_0j2 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t2
private theorem n6791_0_0j3 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t3
private theorem n6791_0_0j5 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t5
private theorem n6791_0_0j6 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6791_0_0v (fun _ => activeSpan131) n6791_0_0t6
private theorem n6791_0_0j7 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t7
private theorem n6791_0_0j8 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t8
private theorem n6791_0_0j9 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6791_0_0v (by simp) n6791_0_0t9
private theorem n6791_0_0j4 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6791_valid endpointValue6792_valid endpointPass6791_4
private theorem n6791_0_0j10 : SpanFeatureComponent (atomOwner ⟨6791,by decide⟩) 131 (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) (⟨17174793,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6791_valid endpointValue6792_valid endpointPass6791_10
theorem atomReplay6791 : Numerics.SpanFeatureBounds (atomOwner ⟨6791,by decide⟩) (atomSpan ⟨6791,by decide⟩) (atomLeft ⟨6791,by decide⟩) (atomRight ⟨6791,by decide⟩) := by
  have hs : atomSpan ⟨6791,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6791,by decide⟩ = (⟨3709712647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6791,by decide⟩ = (⟨17174793,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6791_0_0j0
  · exact n6791_0_0j1
  · exact n6791_0_0j2
  · exact n6791_0_0j3
  · exact n6791_0_0j4
  · exact n6791_0_0j5
  · exact n6791_0_0j6
  · exact n6791_0_0j7
  · exact n6791_0_0j8
  · exact n6791_0_0j9
  · exact n6791_0_0j10
private theorem n6792_0_0j0 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t0
private theorem n6792_0_0j1 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t1
private theorem n6792_0_0j2 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t2
private theorem n6792_0_0j3 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t3
private theorem n6792_0_0j5 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t5
private theorem n6792_0_0j6 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6792_0_0v (fun _ => activeSpan131) n6792_0_0t6
private theorem n6792_0_0j7 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t7
private theorem n6792_0_0j8 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t8
private theorem n6792_0_0j9 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6792_0_0v (by simp) n6792_0_0t9
private theorem n6792_0_0j4 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6792_valid endpointValue6793_valid endpointPass6792_4
private theorem n6792_0_0j10 : SpanFeatureComponent (atomOwner ⟨6792,by decide⟩) 131 (⟨17174793,26214400,by decide,by decide⟩ : ℚ) (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6792_valid endpointValue6793_valid endpointPass6792_10
theorem atomReplay6792 : Numerics.SpanFeatureBounds (atomOwner ⟨6792,by decide⟩) (atomSpan ⟨6792,by decide⟩) (atomLeft ⟨6792,by decide⟩) (atomRight ⟨6792,by decide⟩) := by
  have hs : atomSpan ⟨6792,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6792,by decide⟩ = (⟨17174793,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6792,by decide⟩ = (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6792_0_0j0
  · exact n6792_0_0j1
  · exact n6792_0_0j2
  · exact n6792_0_0j3
  · exact n6792_0_0j4
  · exact n6792_0_0j5
  · exact n6792_0_0j6
  · exact n6792_0_0j7
  · exact n6792_0_0j8
  · exact n6792_0_0j9
  · exact n6792_0_0j10
private theorem n6793_0_0j0 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t0
private theorem n6793_0_0j1 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t1
private theorem n6793_0_0j2 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t2
private theorem n6793_0_0j3 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t3
private theorem n6793_0_0j5 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t5
private theorem n6793_0_0j6 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6793_0_0v (fun _ => activeSpan131) n6793_0_0t6
private theorem n6793_0_0j7 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t7
private theorem n6793_0_0j8 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t8
private theorem n6793_0_0j9 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6793_0_0v (by simp) n6793_0_0t9
private theorem n6793_0_0j4 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6793_valid endpointValue6794_valid endpointPass6793_4
private theorem n6793_0_0j10 : SpanFeatureComponent (atomOwner ⟨6793,by decide⟩) 131 (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) (⟨57966301,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6793_valid endpointValue6794_valid endpointPass6793_10
theorem atomReplay6793 : Numerics.SpanFeatureBounds (atomOwner ⟨6793,by decide⟩) (atomSpan ⟨6793,by decide⟩) (atomLeft ⟨6793,by decide⟩) (atomRight ⟨6793,by decide⟩) := by
  have hs : atomSpan ⟨6793,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6793,by decide⟩ = (⟨3709798829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6793,by decide⟩ = (⟨57966301,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6793_0_0j0
  · exact n6793_0_0j1
  · exact n6793_0_0j2
  · exact n6793_0_0j3
  · exact n6793_0_0j4
  · exact n6793_0_0j5
  · exact n6793_0_0j6
  · exact n6793_0_0j7
  · exact n6793_0_0j8
  · exact n6793_0_0j9
  · exact n6793_0_0j10
private theorem n6794_0_0j0 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t0
private theorem n6794_0_0j1 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t1
private theorem n6794_0_0j2 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t2
private theorem n6794_0_0j3 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t3
private theorem n6794_0_0j5 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t5
private theorem n6794_0_0j6 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6794_0_0v (fun _ => activeSpan131) n6794_0_0t6
private theorem n6794_0_0j7 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t7
private theorem n6794_0_0j8 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t8
private theorem n6794_0_0j9 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6794_0_0v (by simp) n6794_0_0t9
private theorem n6794_0_0j4 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6794_valid endpointValue6795_valid endpointPass6794_4
private theorem n6794_0_0j10 : SpanFeatureComponent (atomOwner ⟨6794,by decide⟩) 131 (⟨57966301,88473600,by decide,by decide⟩ : ℚ) (⟨137403281,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6794_valid endpointValue6795_valid endpointPass6794_10
theorem atomReplay6794 : Numerics.SpanFeatureBounds (atomOwner ⟨6794,by decide⟩) (atomSpan ⟨6794,by decide⟩) (atomLeft ⟨6794,by decide⟩) (atomRight ⟨6794,by decide⟩) := by
  have hs : atomSpan ⟨6794,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6794,by decide⟩ = (⟨57966301,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6794,by decide⟩ = (⟨137403281,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6794_0_0j0
  · exact n6794_0_0j1
  · exact n6794_0_0j2
  · exact n6794_0_0j3
  · exact n6794_0_0j4
  · exact n6794_0_0j5
  · exact n6794_0_0j6
  · exact n6794_0_0j7
  · exact n6794_0_0j8
  · exact n6794_0_0j9
  · exact n6794_0_0j10
private theorem n6795_0_0j0 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t0
private theorem n6795_0_0j1 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t1
private theorem n6795_0_0j2 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t2
private theorem n6795_0_0j3 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t3
private theorem n6795_0_0j5 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t5
private theorem n6795_0_0j6 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6795_0_0v (fun _ => activeSpan131) n6795_0_0t6
private theorem n6795_0_0j7 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t7
private theorem n6795_0_0j8 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t8
private theorem n6795_0_0j9 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6795_0_0v (by simp) n6795_0_0t9
private theorem n6795_0_0j4 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6795_valid endpointValue6796_valid endpointPass6795_4
private theorem n6795_0_0j10 : SpanFeatureComponent (atomOwner ⟨6795,by decide⟩) 131 (⟨137403281,209715200,by decide,by decide⟩ : ℚ) (⟨463741849,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6795_valid endpointValue6796_valid endpointPass6795_10
theorem atomReplay6795 : Numerics.SpanFeatureBounds (atomOwner ⟨6795,by decide⟩) (atomSpan ⟨6795,by decide⟩) (atomLeft ⟨6795,by decide⟩) (atomRight ⟨6795,by decide⟩) := by
  have hs : atomSpan ⟨6795,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6795,by decide⟩ = (⟨137403281,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6795,by decide⟩ = (⟨463741849,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6795_0_0j0
  · exact n6795_0_0j1
  · exact n6795_0_0j2
  · exact n6795_0_0j3
  · exact n6795_0_0j4
  · exact n6795_0_0j5
  · exact n6795_0_0j6
  · exact n6795_0_0j7
  · exact n6795_0_0j8
  · exact n6795_0_0j9
  · exact n6795_0_0j10
private theorem n6796_0_0j0 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t0
private theorem n6796_0_0j1 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t1
private theorem n6796_0_0j2 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t2
private theorem n6796_0_0j3 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t3
private theorem n6796_0_0j5 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t5
private theorem n6796_0_0j6 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6796_0_0v (fun _ => activeSpan131) n6796_0_0t6
private theorem n6796_0_0j7 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t7
private theorem n6796_0_0j8 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t8
private theorem n6796_0_0j9 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6796_0_0v (by simp) n6796_0_0t9
private theorem n6796_0_0j4 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6796_valid endpointValue6797_valid endpointPass6796_4
private theorem n6796_0_0j10 : SpanFeatureComponent (atomOwner ⟨6796,by decide⟩) 131 (⟨463741849,707788800,by decide,by decide⟩ : ℚ) (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6796_valid endpointValue6797_valid endpointPass6796_10
theorem atomReplay6796 : Numerics.SpanFeatureBounds (atomOwner ⟨6796,by decide⟩) (atomSpan ⟨6796,by decide⟩) (atomLeft ⟨6796,by decide⟩) (atomRight ⟨6796,by decide⟩) := by
  have hs : atomSpan ⟨6796,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6796,by decide⟩ = (⟨463741849,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6796,by decide⟩ = (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6796_0_0j0
  · exact n6796_0_0j1
  · exact n6796_0_0j2
  · exact n6796_0_0j3
  · exact n6796_0_0j4
  · exact n6796_0_0j5
  · exact n6796_0_0j6
  · exact n6796_0_0j7
  · exact n6796_0_0j8
  · exact n6796_0_0j9
  · exact n6796_0_0j10
private theorem n6797_0_0j0 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t0
private theorem n6797_0_0j1 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t1
private theorem n6797_0_0j2 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t2
private theorem n6797_0_0j3 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t3
private theorem n6797_0_0j5 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t5
private theorem n6797_0_0j6 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6797_0_0v (fun _ => activeSpan131) n6797_0_0t6
private theorem n6797_0_0j7 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t7
private theorem n6797_0_0j8 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t8
private theorem n6797_0_0j9 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6797_0_0v (by simp) n6797_0_0t9
private theorem n6797_0_0j4 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6797_valid endpointValue6798_valid endpointPass6797_4
private theorem n6797_0_0j10 : SpanFeatureComponent (atomOwner ⟨6797,by decide⟩) 131 (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) (⟨33547,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6797_valid endpointValue6798_valid endpointPass6797_10
theorem atomReplay6797 : Numerics.SpanFeatureBounds (atomOwner ⟨6797,by decide⟩) (atomSpan ⟨6797,by decide⟩) (atomLeft ⟨6797,by decide⟩) (atomRight ⟨6797,by decide⟩) := by
  have hs : atomSpan ⟨6797,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6797,by decide⟩ = (⟨3709981873,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6797,by decide⟩ = (⟨33547,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6797_0_0j0
  · exact n6797_0_0j1
  · exact n6797_0_0j2
  · exact n6797_0_0j3
  · exact n6797_0_0j4
  · exact n6797_0_0j5
  · exact n6797_0_0j6
  · exact n6797_0_0j7
  · exact n6797_0_0j8
  · exact n6797_0_0j9
  · exact n6797_0_0j10
private theorem n6798_0_0j0 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t0
private theorem n6798_0_0j1 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t1
private theorem n6798_0_0j2 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t2
private theorem n6798_0_0j3 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t3
private theorem n6798_0_0j5 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t5
private theorem n6798_0_0j6 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6798_0_0v (fun _ => activeSpan131) n6798_0_0t6
private theorem n6798_0_0j7 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t7
private theorem n6798_0_0j8 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t8
private theorem n6798_0_0j9 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6798_0_0v (by simp) n6798_0_0t9
private theorem n6798_0_0j4 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6798_valid endpointValue6799_valid endpointPass6798_4
private theorem n6798_0_0j10 : SpanFeatureComponent (atomOwner ⟨6798,by decide⟩) 131 (⟨33547,51200,by decide,by decide⟩ : ℚ) (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6798_valid endpointValue6799_valid endpointPass6798_10
theorem atomReplay6798 : Numerics.SpanFeatureBounds (atomOwner ⟨6798,by decide⟩) (atomSpan ⟨6798,by decide⟩) (atomLeft ⟨6798,by decide⟩) (atomRight ⟨6798,by decide⟩) := by
  have hs : atomSpan ⟨6798,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6798,by decide⟩ = (⟨33547,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6798,by decide⟩ = (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6798_0_0j0
  · exact n6798_0_0j1
  · exact n6798_0_0j2
  · exact n6798_0_0j3
  · exact n6798_0_0j4
  · exact n6798_0_0j5
  · exact n6798_0_0j6
  · exact n6798_0_0j7
  · exact n6798_0_0j8
  · exact n6798_0_0j9
  · exact n6798_0_0j10
private theorem n6799_0_0j0 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t0
private theorem n6799_0_0j1 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t1
private theorem n6799_0_0j2 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t2
private theorem n6799_0_0j3 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t3
private theorem n6799_0_0j5 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t5
private theorem n6799_0_0j6 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6799_0_0v (fun _ => activeSpan131) n6799_0_0t6
private theorem n6799_0_0j7 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t7
private theorem n6799_0_0j8 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t8
private theorem n6799_0_0j9 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6799_0_0v (by simp) n6799_0_0t9
private theorem n6799_0_0j4 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6799_valid endpointValue6800_valid endpointPass6799_4
private theorem n6799_0_0j10 : SpanFeatureComponent (atomOwner ⟨6799,by decide⟩) 131 (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) (⟨463766039,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6799_valid endpointValue6800_valid endpointPass6799_10
theorem atomReplay6799 : Numerics.SpanFeatureBounds (atomOwner ⟨6799,by decide⟩) (atomSpan ⟨6799,by decide⟩) (atomLeft ⟨6799,by decide⟩) (atomRight ⟨6799,by decide⟩) := by
  have hs : atomSpan ⟨6799,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6799,by decide⟩ = (⟨3710078639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6799,by decide⟩ = (⟨463766039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6799_0_0j0
  · exact n6799_0_0j1
  · exact n6799_0_0j2
  · exact n6799_0_0j3
  · exact n6799_0_0j4
  · exact n6799_0_0j5
  · exact n6799_0_0j6
  · exact n6799_0_0j7
  · exact n6799_0_0j8
  · exact n6799_0_0j9
  · exact n6799_0_0j10
private theorem n6800_0_0j0 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t0
private theorem n6800_0_0j1 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t1
private theorem n6800_0_0j2 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t2
private theorem n6800_0_0j3 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t3
private theorem n6800_0_0j5 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t5
private theorem n6800_0_0j6 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6800_0_0v (fun _ => activeSpan131) n6800_0_0t6
private theorem n6800_0_0j7 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t7
private theorem n6800_0_0j8 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t8
private theorem n6800_0_0j9 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6800_0_0v (by simp) n6800_0_0t9
private theorem n6800_0_0j4 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6800_valid endpointValue6801_valid endpointPass6800_4
private theorem n6800_0_0j10 : SpanFeatureComponent (atomOwner ⟨6800,by decide⟩) 131 (⟨463766039,707788800,by decide,by decide⟩ : ℚ) (⟨137414031,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6800_valid endpointValue6801_valid endpointPass6800_10
theorem atomReplay6800 : Numerics.SpanFeatureBounds (atomOwner ⟨6800,by decide⟩) (atomSpan ⟨6800,by decide⟩) (atomLeft ⟨6800,by decide⟩) (atomRight ⟨6800,by decide⟩) := by
  have hs : atomSpan ⟨6800,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6800,by decide⟩ = (⟨463766039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6800,by decide⟩ = (⟨137414031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6800_0_0j0
  · exact n6800_0_0j1
  · exact n6800_0_0j2
  · exact n6800_0_0j3
  · exact n6800_0_0j4
  · exact n6800_0_0j5
  · exact n6800_0_0j6
  · exact n6800_0_0j7
  · exact n6800_0_0j8
  · exact n6800_0_0j9
  · exact n6800_0_0j10
private theorem n6801_0_0j0 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t0
private theorem n6801_0_0j1 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t1
private theorem n6801_0_0j2 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t2
private theorem n6801_0_0j3 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t3
private theorem n6801_0_0j5 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t5
private theorem n6801_0_0j6 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6801_0_0v (fun _ => activeSpan131) n6801_0_0t6
private theorem n6801_0_0j7 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t7
private theorem n6801_0_0j8 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t8
private theorem n6801_0_0j9 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6801_0_0v (by simp) n6801_0_0t9
private theorem n6801_0_0j4 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6801_valid endpointValue6802_valid endpointPass6801_4
private theorem n6801_0_0j10 : SpanFeatureComponent (atomOwner ⟨6801,by decide⟩) 131 (⟨137414031,209715200,by decide,by decide⟩ : ℚ) (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6801_valid endpointValue6802_valid endpointPass6801_10
theorem atomReplay6801 : Numerics.SpanFeatureBounds (atomOwner ⟨6801,by decide⟩) (atomSpan ⟨6801,by decide⟩) (atomLeft ⟨6801,by decide⟩) (atomRight ⟨6801,by decide⟩) := by
  have hs : atomSpan ⟨6801,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6801,by decide⟩ = (⟨137414031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6801,by decide⟩ = (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6801_0_0j0
  · exact n6801_0_0j1
  · exact n6801_0_0j2
  · exact n6801_0_0j3
  · exact n6801_0_0j4
  · exact n6801_0_0j5
  · exact n6801_0_0j6
  · exact n6801_0_0j7
  · exact n6801_0_0j8
  · exact n6801_0_0j9
  · exact n6801_0_0j10
private theorem n6802_0_0j0 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t0
private theorem n6802_0_0j1 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t1
private theorem n6802_0_0j2 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t2
private theorem n6802_0_0j3 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t3
private theorem n6802_0_0j5 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t5
private theorem n6802_0_0j6 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6802_0_0v (fun _ => activeSpan131) n6802_0_0t6
private theorem n6802_0_0j7 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t7
private theorem n6802_0_0j8 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t8
private theorem n6802_0_0j9 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6802_0_0v (by simp) n6802_0_0t9
private theorem n6802_0_0j4 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6802_valid endpointValue6803_valid endpointPass6802_4
private theorem n6802_0_0j10 : SpanFeatureComponent (atomOwner ⟨6802,by decide⟩) 131 (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) (⟨57972347,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6802_valid endpointValue6803_valid endpointPass6802_10
theorem atomReplay6802 : Numerics.SpanFeatureBounds (atomOwner ⟨6802,by decide⟩) (atomSpan ⟨6802,by decide⟩) (atomLeft ⟨6802,by decide⟩) (atomRight ⟨6802,by decide⟩) := by
  have hs : atomSpan ⟨6802,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6802,by decide⟩ = (⟨29681635337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6802,by decide⟩ = (⟨57972347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6802_0_0j0
  · exact n6802_0_0j1
  · exact n6802_0_0j2
  · exact n6802_0_0j3
  · exact n6802_0_0j4
  · exact n6802_0_0j5
  · exact n6802_0_0j6
  · exact n6802_0_0j7
  · exact n6802_0_0j8
  · exact n6802_0_0j9
  · exact n6802_0_0j10
private theorem n6803_0_0j0 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t0
private theorem n6803_0_0j1 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t1
private theorem n6803_0_0j2 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t2
private theorem n6803_0_0j3 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t3
private theorem n6803_0_0j5 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t5
private theorem n6803_0_0j6 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6803_0_0v (fun _ => activeSpan131) n6803_0_0t6
private theorem n6803_0_0j7 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t7
private theorem n6803_0_0j8 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t8
private theorem n6803_0_0j9 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6803_0_0v (by simp) n6803_0_0t9
private theorem n6803_0_0j4 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6803_valid endpointValue6804_valid endpointPass6803_4
private theorem n6803_0_0j10 : SpanFeatureComponent (atomOwner ⟨6803,by decide⟩) 131 (⟨57972347,88473600,by decide,by decide⟩ : ℚ) (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6803_valid endpointValue6804_valid endpointPass6803_10
theorem atomReplay6803 : Numerics.SpanFeatureBounds (atomOwner ⟨6803,by decide⟩) (atomSpan ⟨6803,by decide⟩) (atomLeft ⟨6803,by decide⟩) (atomRight ⟨6803,by decide⟩) := by
  have hs : atomSpan ⟨6803,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6803,by decide⟩ = (⟨57972347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6803,by decide⟩ = (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6803_0_0j0
  · exact n6803_0_0j1
  · exact n6803_0_0j2
  · exact n6803_0_0j3
  · exact n6803_0_0j4
  · exact n6803_0_0j5
  · exact n6803_0_0j6
  · exact n6803_0_0j7
  · exact n6803_0_0j8
  · exact n6803_0_0j9
  · exact n6803_0_0j10
private theorem n6804_0_0j0 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t0
private theorem n6804_0_0j1 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t1
private theorem n6804_0_0j2 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t2
private theorem n6804_0_0j3 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t3
private theorem n6804_0_0j5 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t5
private theorem n6804_0_0j6 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6804_0_0v (fun _ => activeSpan131) n6804_0_0t6
private theorem n6804_0_0j7 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t7
private theorem n6804_0_0j8 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t8
private theorem n6804_0_0j9 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6804_0_0v (by simp) n6804_0_0t9
private theorem n6804_0_0j4 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6804_valid endpointValue6805_valid endpointPass6804_4
private theorem n6804_0_0j10 : SpanFeatureComponent (atomOwner ⟨6804,by decide⟩) 131 (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6804_valid endpointValue6805_valid endpointPass6804_10
theorem atomReplay6804 : Numerics.SpanFeatureBounds (atomOwner ⟨6804,by decide⟩) (atomSpan ⟨6804,by decide⟩) (atomLeft ⟨6804,by decide⟩) (atomRight ⟨6804,by decide⟩) := by
  have hs : atomSpan ⟨6804,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6804,by decide⟩ = (⟨1099335173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6804,by decide⟩ = (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6804_0_0j0
  · exact n6804_0_0j1
  · exact n6804_0_0j2
  · exact n6804_0_0j3
  · exact n6804_0_0j4
  · exact n6804_0_0j5
  · exact n6804_0_0j6
  · exact n6804_0_0j7
  · exact n6804_0_0j8
  · exact n6804_0_0j9
  · exact n6804_0_0j10
private theorem n6805_0_0j0 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t0
private theorem n6805_0_0j1 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t1
private theorem n6805_0_0j2 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t2
private theorem n6805_0_0j3 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t3
private theorem n6805_0_0j5 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t5
private theorem n6805_0_0j6 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6805_0_0v (fun _ => activeSpan131) n6805_0_0t6
private theorem n6805_0_0j7 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t7
private theorem n6805_0_0j8 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t8
private theorem n6805_0_0j9 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6805_0_0v (by simp) n6805_0_0t9
private theorem n6805_0_0j4 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6805_valid endpointValue6806_valid endpointPass6805_4
private theorem n6805_0_0j10 : SpanFeatureComponent (atomOwner ⟨6805,by decide⟩) 131 (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6805_valid endpointValue6806_valid endpointPass6805_10
theorem atomReplay6805 : Numerics.SpanFeatureBounds (atomOwner ⟨6805,by decide⟩) (atomSpan ⟨6805,by decide⟩) (atomLeft ⟨6805,by decide⟩) (atomRight ⟨6805,by decide⟩) := by
  have hs : atomSpan ⟨6805,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6805,by decide⟩ = (⟨3710282419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6805,by decide⟩ = (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6805_0_0j0
  · exact n6805_0_0j1
  · exact n6805_0_0j2
  · exact n6805_0_0j3
  · exact n6805_0_0j4
  · exact n6805_0_0j5
  · exact n6805_0_0j6
  · exact n6805_0_0j7
  · exact n6805_0_0j8
  · exact n6805_0_0j9
  · exact n6805_0_0j10
private theorem n6806_0_0j0 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t0
private theorem n6806_0_0j1 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t1
private theorem n6806_0_0j2 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t2
private theorem n6806_0_0j3 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t3
private theorem n6806_0_0j5 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t5
private theorem n6806_0_0j6 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6806_0_0v (fun _ => activeSpan131) n6806_0_0t6
private theorem n6806_0_0j7 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t7
private theorem n6806_0_0j8 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t8
private theorem n6806_0_0j9 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6806_0_0v (by simp) n6806_0_0t9
private theorem n6806_0_0j4 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6806_valid endpointValue6807_valid endpointPass6806_4
private theorem n6806_0_0j10 : SpanFeatureComponent (atomOwner ⟨6806,by decide⟩) 131 (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) (⟨17177479,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6806_valid endpointValue6807_valid endpointPass6806_10
theorem atomReplay6806 : Numerics.SpanFeatureBounds (atomOwner ⟨6806,by decide⟩) (atomSpan ⟨6806,by decide⟩) (atomLeft ⟨6806,by decide⟩) (atomRight ⟨6806,by decide⟩) := by
  have hs : atomSpan ⟨6806,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6806,by decide⟩ = (⟨29682470701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6806,by decide⟩ = (⟨17177479,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6806_0_0j0
  · exact n6806_0_0j1
  · exact n6806_0_0j2
  · exact n6806_0_0j3
  · exact n6806_0_0j4
  · exact n6806_0_0j5
  · exact n6806_0_0j6
  · exact n6806_0_0j7
  · exact n6806_0_0j8
  · exact n6806_0_0j9
  · exact n6806_0_0j10
private theorem n6807_0_0j0 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t0
private theorem n6807_0_0j1 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t1
private theorem n6807_0_0j2 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t2
private theorem n6807_0_0j3 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t3
private theorem n6807_0_0j5 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t5
private theorem n6807_0_0j6 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6807_0_0v (fun _ => activeSpan131) n6807_0_0t6
private theorem n6807_0_0j7 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t7
private theorem n6807_0_0j8 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t8
private theorem n6807_0_0j9 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6807_0_0v (by simp) n6807_0_0t9
private theorem n6807_0_0j4 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6807_valid endpointValue6808_valid endpointPass6807_4
private theorem n6807_0_0j10 : SpanFeatureComponent (atomOwner ⟨6807,by decide⟩) 131 (⟨17177479,26214400,by decide,by decide⟩ : ℚ) (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6807_valid endpointValue6808_valid endpointPass6807_10
theorem atomReplay6807 : Numerics.SpanFeatureBounds (atomOwner ⟨6807,by decide⟩) (atomSpan ⟨6807,by decide⟩) (atomLeft ⟨6807,by decide⟩) (atomRight ⟨6807,by decide⟩) := by
  have hs : atomSpan ⟨6807,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6807,by decide⟩ = (⟨17177479,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6807,by decide⟩ = (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6807_0_0j0
  · exact n6807_0_0j1
  · exact n6807_0_0j2
  · exact n6807_0_0j3
  · exact n6807_0_0j4
  · exact n6807_0_0j5
  · exact n6807_0_0j6
  · exact n6807_0_0j7
  · exact n6807_0_0j8
  · exact n6807_0_0j9
  · exact n6807_0_0j10
private theorem n6808_0_0j0 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t0
private theorem n6808_0_0j1 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t1
private theorem n6808_0_0j2 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t2
private theorem n6808_0_0j3 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t3
private theorem n6808_0_0j5 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t5
private theorem n6808_0_0j6 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6808_0_0v (fun _ => activeSpan131) n6808_0_0t6
private theorem n6808_0_0j7 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t7
private theorem n6808_0_0j8 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t8
private theorem n6808_0_0j9 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6808_0_0v (by simp) n6808_0_0t9
private theorem n6808_0_0j4 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6808_valid endpointValue6809_valid endpointPass6808_4
private theorem n6808_0_0j10 : SpanFeatureComponent (atomOwner ⟨6808,by decide⟩) 131 (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6808_valid endpointValue6809_valid endpointPass6808_10
theorem atomReplay6808 : Numerics.SpanFeatureBounds (atomOwner ⟨6808,by decide⟩) (atomSpan ⟨6808,by decide⟩) (atomLeft ⟨6808,by decide⟩) (atomRight ⟨6808,by decide⟩) := by
  have hs : atomSpan ⟨6808,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6808,by decide⟩ = (⟨29682898379,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6808,by decide⟩ = (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6808_0_0j0
  · exact n6808_0_0j1
  · exact n6808_0_0j2
  · exact n6808_0_0j3
  · exact n6808_0_0j4
  · exact n6808_0_0j5
  · exact n6808_0_0j6
  · exact n6808_0_0j7
  · exact n6808_0_0j8
  · exact n6808_0_0j9
  · exact n6808_0_0j10
private theorem n6809_0_0j0 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t0
private theorem n6809_0_0j1 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t1
private theorem n6809_0_0j2 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t2
private theorem n6809_0_0j3 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t3
private theorem n6809_0_0j5 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t5
private theorem n6809_0_0j6 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6809_0_0v (fun _ => activeSpan131) n6809_0_0t6
private theorem n6809_0_0j7 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t7
private theorem n6809_0_0j8 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t8
private theorem n6809_0_0j9 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6809_0_0v (by simp) n6809_0_0t9
private theorem n6809_0_0j4 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6809_valid endpointValue6810_valid endpointPass6809_4
private theorem n6809_0_0j10 : SpanFeatureComponent (atomOwner ⟨6809,by decide⟩) 131 (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6809_valid endpointValue6810_valid endpointPass6809_10
theorem atomReplay6809 : Numerics.SpanFeatureBounds (atomOwner ⟨6809,by decide⟩) (atomSpan ⟨6809,by decide⟩) (atomLeft ⟨6809,by decide⟩) (atomRight ⟨6809,by decide⟩) := by
  have hs : atomSpan ⟨6809,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6809,by decide⟩ = (⟨3710389337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6809,by decide⟩ = (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6809_0_0j0
  · exact n6809_0_0j1
  · exact n6809_0_0j2
  · exact n6809_0_0j3
  · exact n6809_0_0j4
  · exact n6809_0_0j5
  · exact n6809_0_0j6
  · exact n6809_0_0j7
  · exact n6809_0_0j8
  · exact n6809_0_0j9
  · exact n6809_0_0j10
private theorem n6810_0_0j0 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t0
private theorem n6810_0_0j1 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t1
private theorem n6810_0_0j2 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t2
private theorem n6810_0_0j3 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t3
private theorem n6810_0_0j5 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t5
private theorem n6810_0_0j6 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6810_0_0v (fun _ => activeSpan131) n6810_0_0t6
private theorem n6810_0_0j7 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t7
private theorem n6810_0_0j8 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t8
private theorem n6810_0_0j9 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6810_0_0v (by simp) n6810_0_0t9
private theorem n6810_0_0j4 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6810_valid endpointValue6811_valid endpointPass6810_4
private theorem n6810_0_0j10 : SpanFeatureComponent (atomOwner ⟨6810,by decide⟩) 131 (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) (⟨7246961,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6810_valid endpointValue6811_valid endpointPass6810_10
theorem atomReplay6810 : Numerics.SpanFeatureBounds (atomOwner ⟨6810,by decide⟩) (atomSpan ⟨6810,by decide⟩) (atomLeft ⟨6810,by decide⟩) (atomRight ⟨6810,by decide⟩) := by
  have hs : atomSpan ⟨6810,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6810,by decide⟩ = (⟨1099382691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6810,by decide⟩ = (⟨7246961,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6810_0_0j0
  · exact n6810_0_0j1
  · exact n6810_0_0j2
  · exact n6810_0_0j3
  · exact n6810_0_0j4
  · exact n6810_0_0j5
  · exact n6810_0_0j6
  · exact n6810_0_0j7
  · exact n6810_0_0j8
  · exact n6810_0_0j9
  · exact n6810_0_0j10
private theorem n6811_0_0j0 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t0
private theorem n6811_0_0j1 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t1
private theorem n6811_0_0j2 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t2
private theorem n6811_0_0j3 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t3
private theorem n6811_0_0j5 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t5
private theorem n6811_0_0j6 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6811_0_0v (fun _ => activeSpan131) n6811_0_0t6
private theorem n6811_0_0j7 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t7
private theorem n6811_0_0j8 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t8
private theorem n6811_0_0j9 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6811_0_0v (by simp) n6811_0_0t9
private theorem n6811_0_0j4 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6811_valid endpointValue6812_valid endpointPass6811_4
private theorem n6811_0_0j10 : SpanFeatureComponent (atomOwner ⟨6811,by decide⟩) 131 (⟨7246961,11059200,by decide,by decide⟩ : ℚ) (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6811_valid endpointValue6812_valid endpointPass6811_10
theorem atomReplay6811 : Numerics.SpanFeatureBounds (atomOwner ⟨6811,by decide⟩) (atomSpan ⟨6811,by decide⟩) (atomLeft ⟨6811,by decide⟩) (atomRight ⟨6811,by decide⟩) := by
  have hs : atomSpan ⟨6811,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6811,by decide⟩ = (⟨7246961,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6811,by decide⟩ = (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6811_0_0j0
  · exact n6811_0_0j1
  · exact n6811_0_0j2
  · exact n6811_0_0j3
  · exact n6811_0_0j4
  · exact n6811_0_0j5
  · exact n6811_0_0j6
  · exact n6811_0_0j7
  · exact n6811_0_0j8
  · exact n6811_0_0j9
  · exact n6811_0_0j10
private theorem n6812_0_0j0 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t0
private theorem n6812_0_0j1 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t1
private theorem n6812_0_0j2 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t2
private theorem n6812_0_0j3 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t3
private theorem n6812_0_0j5 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t5
private theorem n6812_0_0j6 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6812_0_0v (fun _ => activeSpan131) n6812_0_0t6
private theorem n6812_0_0j7 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t7
private theorem n6812_0_0j8 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t8
private theorem n6812_0_0j9 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6812_0_0v (by simp) n6812_0_0t9
private theorem n6812_0_0j4 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6812_valid endpointValue6813_valid endpointPass6812_4
private theorem n6812_0_0j10 : SpanFeatureComponent (atomOwner ⟨6812,by decide⟩) 131 (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) (⟨137425909,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6812_valid endpointValue6813_valid endpointPass6812_10
theorem atomReplay6812 : Numerics.SpanFeatureBounds (atomOwner ⟨6812,by decide⟩) (atomSpan ⟨6812,by decide⟩) (atomLeft ⟨6812,by decide⟩) (atomRight ⟨6812,by decide⟩) := by
  have hs : atomSpan ⟨6812,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6812,by decide⟩ = (⟨29683773487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6812,by decide⟩ = (⟨137425909,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6812_0_0j0
  · exact n6812_0_0j1
  · exact n6812_0_0j2
  · exact n6812_0_0j3
  · exact n6812_0_0j4
  · exact n6812_0_0j5
  · exact n6812_0_0j6
  · exact n6812_0_0j7
  · exact n6812_0_0j8
  · exact n6812_0_0j9
  · exact n6812_0_0j10
private theorem n6813_0_0j0 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t0
private theorem n6813_0_0j1 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t1
private theorem n6813_0_0j2 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t2
private theorem n6813_0_0j3 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t3
private theorem n6813_0_0j5 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t5
private theorem n6813_0_0j6 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6813_0_0v (fun _ => activeSpan131) n6813_0_0t6
private theorem n6813_0_0j7 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t7
private theorem n6813_0_0j8 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t8
private theorem n6813_0_0j9 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6813_0_0v (by simp) n6813_0_0t9
private theorem n6813_0_0j4 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6813_valid endpointValue6814_valid endpointPass6813_4
private theorem n6813_0_0j10 : SpanFeatureComponent (atomOwner ⟨6813,by decide⟩) 131 (⟨137425909,209715200,by decide,by decide⟩ : ℚ) (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6813_valid endpointValue6814_valid endpointPass6813_10
theorem atomReplay6813 : Numerics.SpanFeatureBounds (atomOwner ⟨6813,by decide⟩) (atomSpan ⟨6813,by decide⟩) (atomLeft ⟨6813,by decide⟩) (atomRight ⟨6813,by decide⟩) := by
  have hs : atomSpan ⟨6813,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6813,by decide⟩ = (⟨137425909,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6813,by decide⟩ = (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6813_0_0j0
  · exact n6813_0_0j1
  · exact n6813_0_0j2
  · exact n6813_0_0j3
  · exact n6813_0_0j4
  · exact n6813_0_0j5
  · exact n6813_0_0j6
  · exact n6813_0_0j7
  · exact n6813_0_0j8
  · exact n6813_0_0j9
  · exact n6813_0_0j10
private theorem n6814_0_0j0 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t0
private theorem n6814_0_0j1 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t1
private theorem n6814_0_0j2 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t2
private theorem n6814_0_0j3 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t3
private theorem n6814_0_0j5 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t5
private theorem n6814_0_0j6 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6814_0_0v (fun _ => activeSpan131) n6814_0_0t6
private theorem n6814_0_0j7 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t7
private theorem n6814_0_0j8 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t8
private theorem n6814_0_0j9 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6814_0_0v (by simp) n6814_0_0t9
private theorem n6814_0_0j4 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6814_valid endpointValue6815_valid endpointPass6814_4
private theorem n6814_0_0j10 : SpanFeatureComponent (atomOwner ⟨6814,by decide⟩) 131 (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) (⟨463819483,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6814_valid endpointValue6815_valid endpointPass6814_10
theorem atomReplay6814 : Numerics.SpanFeatureBounds (atomOwner ⟨6814,by decide⟩) (atomSpan ⟨6814,by decide⟩) (atomLeft ⟨6814,by decide⟩) (atomRight ⟨6814,by decide⟩) := by
  have hs : atomSpan ⟨6814,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6814,by decide⟩ = (⟨29684220821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6814,by decide⟩ = (⟨463819483,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6814_0_0j0
  · exact n6814_0_0j1
  · exact n6814_0_0j2
  · exact n6814_0_0j3
  · exact n6814_0_0j4
  · exact n6814_0_0j5
  · exact n6814_0_0j6
  · exact n6814_0_0j7
  · exact n6814_0_0j8
  · exact n6814_0_0j9
  · exact n6814_0_0j10
private theorem n6815_0_0j0 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t0
private theorem n6815_0_0j1 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t1
private theorem n6815_0_0j2 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t2
private theorem n6815_0_0j3 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t3
private theorem n6815_0_0j5 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t5
private theorem n6815_0_0j6 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6815_0_0v (fun _ => activeSpan131) n6815_0_0t6
private theorem n6815_0_0j7 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t7
private theorem n6815_0_0j8 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t8
private theorem n6815_0_0j9 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6815_0_0v (by simp) n6815_0_0t9
private theorem n6815_0_0j4 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6815_valid endpointValue6816_valid endpointPass6815_4
private theorem n6815_0_0j10 : SpanFeatureComponent (atomOwner ⟨6815,by decide⟩) 131 (⟨463819483,707788800,by decide,by decide⟩ : ℚ) (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6815_valid endpointValue6816_valid endpointPass6815_10
theorem atomReplay6815 : Numerics.SpanFeatureBounds (atomOwner ⟨6815,by decide⟩) (atomSpan ⟨6815,by decide⟩) (atomLeft ⟨6815,by decide⟩) (atomRight ⟨6815,by decide⟩) := by
  have hs : atomSpan ⟨6815,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6815,by decide⟩ = (⟨463819483,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6815,by decide⟩ = (⟨1099432393,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6815_0_0j0
  · exact n6815_0_0j1
  · exact n6815_0_0j2
  · exact n6815_0_0j3
  · exact n6815_0_0j4
  · exact n6815_0_0j5
  · exact n6815_0_0j6
  · exact n6815_0_0j7
  · exact n6815_0_0j8
  · exact n6815_0_0j9
  · exact n6815_0_0j10

theorem replayPart212 : CoversIndices AtomReplayed 6784 6816 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6784 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6784
  · intro h
    exact atomReplay6785
  · intro h
    exact atomReplay6786
  · intro h
    exact atomReplay6787
  · intro h
    exact atomReplay6788
  · intro h
    exact atomReplay6789
  · intro h
    exact atomReplay6790
  · intro h
    exact atomReplay6791
  · intro h
    exact atomReplay6792
  · intro h
    exact atomReplay6793
  · intro h
    exact atomReplay6794
  · intro h
    exact atomReplay6795
  · intro h
    exact atomReplay6796
  · intro h
    exact atomReplay6797
  · intro h
    exact atomReplay6798
  · intro h
    exact atomReplay6799
  · intro h
    exact atomReplay6800
  · intro h
    exact atomReplay6801
  · intro h
    exact atomReplay6802
  · intro h
    exact atomReplay6803
  · intro h
    exact atomReplay6804
  · intro h
    exact atomReplay6805
  · intro h
    exact atomReplay6806
  · intro h
    exact atomReplay6807
  · intro h
    exact atomReplay6808
  · intro h
    exact atomReplay6809
  · intro h
    exact atomReplay6810
  · intro h
    exact atomReplay6811
  · intro h
    exact atomReplay6812
  · intro h
    exact atomReplay6813
  · intro h
    exact atomReplay6814
  · intro h
    exact atomReplay6815
end Frankl.CertificateFeature
