import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part297
import Frankl.CertificateFeatureReplay.Part295
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9504_0_0j0 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t0
private theorem n9504_0_0j1 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t1
private theorem n9504_0_0j2 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t2
private theorem n9504_0_0j3 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t3
private theorem n9504_0_0j5 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t5
private theorem n9504_0_0j6 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9504_0_0v (fun _ => activeSpan135) n9504_0_0t6
private theorem n9504_0_0j7 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t7
private theorem n9504_0_0j8 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t8
private theorem n9504_0_0j9 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9504_0_0v (by simp) n9504_0_0t9
private theorem n9504_0_0j4 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9504_valid endpointValue9505_valid endpointPass9504_4
private theorem n9504_0_0j10 : SpanFeatureComponent (atomOwner ⟨9504,by decide⟩) 135 (⟨2223747,3276800,by decide,by decide⟩ : ℚ) (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9504_valid endpointValue9505_valid endpointPass9504_10
theorem atomReplay9504 : Numerics.SpanFeatureBounds (atomOwner ⟨9504,by decide⟩) (atomSpan ⟨9504,by decide⟩) (atomLeft ⟨9504,by decide⟩) (atomRight ⟨9504,by decide⟩) := by
  have hs : atomSpan ⟨9504,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9504,by decide⟩ = (⟨2223747,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9504,by decide⟩ = (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9504_0_0j0
  · exact n9504_0_0j1
  · exact n9504_0_0j2
  · exact n9504_0_0j3
  · exact n9504_0_0j4
  · exact n9504_0_0j5
  · exact n9504_0_0j6
  · exact n9504_0_0j7
  · exact n9504_0_0j8
  · exact n9504_0_0j9
  · exact n9504_0_0j10
private theorem n9505_0_0j0 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t0
private theorem n9505_0_0j1 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t1
private theorem n9505_0_0j2 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t2
private theorem n9505_0_0j3 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t3
private theorem n9505_0_0j5 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t5
private theorem n9505_0_0j6 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9505_0_0v (fun _ => activeSpan135) n9505_0_0t6
private theorem n9505_0_0j7 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t7
private theorem n9505_0_0j8 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t8
private theorem n9505_0_0j9 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9505_0_0v (by simp) n9505_0_0t9
private theorem n9505_0_0j4 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9505_valid endpointValue9506_valid endpointPass9505_4
private theorem n9505_0_0j10 : SpanFeatureComponent (atomOwner ⟨9505,by decide⟩) 135 (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9505_valid endpointValue9506_valid endpointPass9505_10
theorem atomReplay9505 : Numerics.SpanFeatureBounds (atomOwner ⟨9505,by decide⟩) (atomSpan ⟨9505,by decide⟩) (atomLeft ⟨9505,by decide⟩) (atomRight ⟨9505,by decide⟩) := by
  have hs : atomSpan ⟨9505,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9505,by decide⟩ = (⟨6148295467,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9505,by decide⟩ = (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9505_0_0j0
  · exact n9505_0_0j1
  · exact n9505_0_0j2
  · exact n9505_0_0j3
  · exact n9505_0_0j4
  · exact n9505_0_0j5
  · exact n9505_0_0j6
  · exact n9505_0_0j7
  · exact n9505_0_0j8
  · exact n9505_0_0j9
  · exact n9505_0_0j10
private theorem n9506_0_0j0 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t0
private theorem n9506_0_0j1 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t1
private theorem n9506_0_0j2 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t2
private theorem n9506_0_0j3 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t3
private theorem n9506_0_0j5 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t5
private theorem n9506_0_0j6 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9506_0_0v (fun _ => activeSpan135) n9506_0_0t6
private theorem n9506_0_0j7 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t7
private theorem n9506_0_0j8 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t8
private theorem n9506_0_0j9 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9506_0_0v (by simp) n9506_0_0t9
private theorem n9506_0_0j4 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9506_valid endpointValue9507_valid endpointPass9506_4
private theorem n9506_0_0j10 : SpanFeatureComponent (atomOwner ⟨9506,by decide⟩) 135 (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) (⟨227720539,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9506_valid endpointValue9507_valid endpointPass9506_10
theorem atomReplay9506 : Numerics.SpanFeatureBounds (atomOwner ⟨9506,by decide⟩) (atomSpan ⟨9506,by decide⟩) (atomLeft ⟨9506,by decide⟩) (atomRight ⟨9506,by decide⟩) := by
  have hs : atomSpan ⟨9506,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9506,by decide⟩ = (⟨3842734427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9506,by decide⟩ = (⟨227720539,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9506_0_0j0
  · exact n9506_0_0j1
  · exact n9506_0_0j2
  · exact n9506_0_0j3
  · exact n9506_0_0j4
  · exact n9506_0_0j5
  · exact n9506_0_0j6
  · exact n9506_0_0j7
  · exact n9506_0_0j8
  · exact n9506_0_0j9
  · exact n9506_0_0j10
private theorem n9507_0_0j0 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t0
private theorem n9507_0_0j1 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t1
private theorem n9507_0_0j2 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t2
private theorem n9507_0_0j3 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t3
private theorem n9507_0_0j5 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t5
private theorem n9507_0_0j6 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9507_0_0v (fun _ => activeSpan135) n9507_0_0t6
private theorem n9507_0_0j7 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t7
private theorem n9507_0_0j8 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t8
private theorem n9507_0_0j9 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9507_0_0v (by simp) n9507_0_0t9
private theorem n9507_0_0j4 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9507_valid endpointValue9508_valid endpointPass9507_4
private theorem n9507_0_0j10 : SpanFeatureComponent (atomOwner ⟨9507,by decide⟩) 135 (⟨227720539,335544320,by decide,by decide⟩ : ℚ) (⟨480354209,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9507_valid endpointValue9508_valid endpointPass9507_10
theorem atomReplay9507 : Numerics.SpanFeatureBounds (atomOwner ⟨9507,by decide⟩) (atomSpan ⟨9507,by decide⟩) (atomLeft ⟨9507,by decide⟩) (atomRight ⟨9507,by decide⟩) := by
  have hs : atomSpan ⟨9507,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9507,by decide⟩ = (⟨227720539,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9507,by decide⟩ = (⟨480354209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9507_0_0j0
  · exact n9507_0_0j1
  · exact n9507_0_0j2
  · exact n9507_0_0j3
  · exact n9507_0_0j4
  · exact n9507_0_0j5
  · exact n9507_0_0j6
  · exact n9507_0_0j7
  · exact n9507_0_0j8
  · exact n9507_0_0j9
  · exact n9507_0_0j10
private theorem n9508_0_0j0 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t0
private theorem n9508_0_0j1 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t1
private theorem n9508_0_0j2 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t2
private theorem n9508_0_0j3 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t3
private theorem n9508_0_0j5 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t5
private theorem n9508_0_0j6 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9508_0_0v (fun _ => activeSpan135) n9508_0_0t6
private theorem n9508_0_0j7 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t7
private theorem n9508_0_0j8 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t8
private theorem n9508_0_0j9 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9508_0_0v (by simp) n9508_0_0t9
private theorem n9508_0_0j4 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9508_valid endpointValue9509_valid endpointPass9508_4
private theorem n9508_0_0j10 : SpanFeatureComponent (atomOwner ⟨9508,by decide⟩) 135 (⟨480354209,707788800,by decide,by decide⟩ : ℚ) (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9508_valid endpointValue9509_valid endpointPass9508_10
theorem atomReplay9508 : Numerics.SpanFeatureBounds (atomOwner ⟨9508,by decide⟩) (atomSpan ⟨9508,by decide⟩) (atomLeft ⟨9508,by decide⟩) (atomRight ⟨9508,by decide⟩) := by
  have hs : atomSpan ⟨9508,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9508,by decide⟩ = (⟨480354209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9508,by decide⟩ = (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9508_0_0j0
  · exact n9508_0_0j1
  · exact n9508_0_0j2
  · exact n9508_0_0j3
  · exact n9508_0_0j4
  · exact n9508_0_0j5
  · exact n9508_0_0j6
  · exact n9508_0_0j7
  · exact n9508_0_0j8
  · exact n9508_0_0j9
  · exact n9508_0_0j10
private theorem n9509_0_0j0 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t0
private theorem n9509_0_0j1 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t1
private theorem n9509_0_0j2 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t2
private theorem n9509_0_0j3 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t3
private theorem n9509_0_0j5 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t5
private theorem n9509_0_0j6 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9509_0_0v (fun _ => activeSpan135) n9509_0_0t6
private theorem n9509_0_0j7 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t7
private theorem n9509_0_0j8 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t8
private theorem n9509_0_0j9 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9509_0_0v (by simp) n9509_0_0t9
private theorem n9509_0_0j4 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9509_valid endpointValue9510_valid endpointPass9509_4
private theorem n9509_0_0j10 : SpanFeatureComponent (atomOwner ⟨9509,by decide⟩) 135 (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) (⟨28466167,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9509_valid endpointValue9510_valid endpointPass9509_10
theorem atomReplay9509 : Numerics.SpanFeatureBounds (atomOwner ⟨9509,by decide⟩) (atomSpan ⟨9509,by decide⟩) (atomLeft ⟨9509,by decide⟩) (atomRight ⟨9509,by decide⟩) := by
  have hs : atomSpan ⟨9509,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9509,by decide⟩ = (⟨30743065243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9509,by decide⟩ = (⟨28466167,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9509_0_0j0
  · exact n9509_0_0j1
  · exact n9509_0_0j2
  · exact n9509_0_0j3
  · exact n9509_0_0j4
  · exact n9509_0_0j5
  · exact n9509_0_0j6
  · exact n9509_0_0j7
  · exact n9509_0_0j8
  · exact n9509_0_0j9
  · exact n9509_0_0j10
private theorem n9510_0_0j0 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t0
private theorem n9510_0_0j1 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t1
private theorem n9510_0_0j2 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t2
private theorem n9510_0_0j3 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t3
private theorem n9510_0_0j5 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t5
private theorem n9510_0_0j6 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9510_0_0v (fun _ => activeSpan135) n9510_0_0t6
private theorem n9510_0_0j7 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t7
private theorem n9510_0_0j8 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t8
private theorem n9510_0_0j9 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9510_0_0v (by simp) n9510_0_0t9
private theorem n9510_0_0j4 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9510_valid endpointValue9511_valid endpointPass9510_4
private theorem n9510_0_0j10 : SpanFeatureComponent (atomOwner ⟨9510,by decide⟩) 135 (⟨28466167,41943040,by decide,by decide⟩ : ℚ) (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9510_valid endpointValue9511_valid endpointPass9510_10
theorem atomReplay9510 : Numerics.SpanFeatureBounds (atomOwner ⟨9510,by decide⟩) (atomSpan ⟨9510,by decide⟩) (atomLeft ⟨9510,by decide⟩) (atomRight ⟨9510,by decide⟩) := by
  have hs : atomSpan ⟨9510,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9510,by decide⟩ = (⟨28466167,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9510,by decide⟩ = (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9510_0_0j0
  · exact n9510_0_0j1
  · exact n9510_0_0j2
  · exact n9510_0_0j3
  · exact n9510_0_0j4
  · exact n9510_0_0j5
  · exact n9510_0_0j6
  · exact n9510_0_0j7
  · exact n9510_0_0j8
  · exact n9510_0_0j9
  · exact n9510_0_0j10
private theorem n9511_0_0j0 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t0
private theorem n9511_0_0j1 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t1
private theorem n9511_0_0j2 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t2
private theorem n9511_0_0j3 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t3
private theorem n9511_0_0j5 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t5
private theorem n9511_0_0j6 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9511_0_0v (fun _ => activeSpan135) n9511_0_0t6
private theorem n9511_0_0j7 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t7
private theorem n9511_0_0j8 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t8
private theorem n9511_0_0j9 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9511_0_0v (by simp) n9511_0_0t9
private theorem n9511_0_0j4 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9511_valid endpointValue9512_valid endpointPass9511_4
private theorem n9511_0_0j10 : SpanFeatureComponent (atomOwner ⟨9511,by decide⟩) 135 (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) (⟨733,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9511_valid endpointValue9512_valid endpointPass9511_10
theorem atomReplay9511 : Numerics.SpanFeatureBounds (atomOwner ⟨9511,by decide⟩) (atomSpan ⟨9511,by decide⟩) (atomLeft ⟨9511,by decide⟩) (atomRight ⟨9511,by decide⟩) := by
  have hs : atomSpan ⟨9511,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9511,by decide⟩ = (⟨30743854721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9511,by decide⟩ = (⟨733,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9511_0_0j0
  · exact n9511_0_0j1
  · exact n9511_0_0j2
  · exact n9511_0_0j3
  · exact n9511_0_0j4
  · exact n9511_0_0j5
  · exact n9511_0_0j6
  · exact n9511_0_0j7
  · exact n9511_0_0j8
  · exact n9511_0_0j9
  · exact n9511_0_0j10
private theorem n9512_0_0j0 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t0
private theorem n9512_0_0j1 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t1
private theorem n9512_0_0j2 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t2
private theorem n9512_0_0j3 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t3
private theorem n9512_0_0j5 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t5
private theorem n9512_0_0j6 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9512_0_0v (fun _ => activeSpan135) n9512_0_0t6
private theorem n9512_0_0j7 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t7
private theorem n9512_0_0j8 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t8
private theorem n9512_0_0j9 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9512_0_0v (by simp) n9512_0_0t9
private theorem n9512_0_0j4 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9512_valid endpointValue9513_valid endpointPass9512_4
private theorem n9512_0_0j10 : SpanFeatureComponent (atomOwner ⟨9512,by decide⟩) 135 (⟨733,1080,by decide,by decide⟩ : ℚ) (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9512_valid endpointValue9513_valid endpointPass9512_10
theorem atomReplay9512 : Numerics.SpanFeatureBounds (atomOwner ⟨9512,by decide⟩) (atomSpan ⟨9512,by decide⟩) (atomLeft ⟨9512,by decide⟩) (atomRight ⟨9512,by decide⟩) := by
  have hs : atomSpan ⟨9512,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9512,by decide⟩ = (⟨733,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9512,by decide⟩ = (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9512_0_0j0
  · exact n9512_0_0j1
  · exact n9512_0_0j2
  · exact n9512_0_0j3
  · exact n9512_0_0j4
  · exact n9512_0_0j5
  · exact n9512_0_0j6
  · exact n9512_0_0j7
  · exact n9512_0_0j8
  · exact n9512_0_0j9
  · exact n9512_0_0j10
private theorem n9513_0_0j0 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t0
private theorem n9513_0_0j1 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t1
private theorem n9513_0_0j2 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t2
private theorem n9513_0_0j3 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t3
private theorem n9513_0_0j5 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t5
private theorem n9513_0_0j6 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9513_0_0v (fun _ => activeSpan135) n9513_0_0t6
private theorem n9513_0_0j7 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t7
private theorem n9513_0_0j8 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t8
private theorem n9513_0_0j9 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9513_0_0v (by simp) n9513_0_0t9
private theorem n9513_0_0j4 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9513_valid endpointValue9514_valid endpointPass9513_4
private theorem n9513_0_0j10 : SpanFeatureComponent (atomOwner ⟨9513,by decide⟩) 135 (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9513_valid endpointValue9514_valid endpointPass9513_10
theorem atomReplay9513 : Numerics.SpanFeatureBounds (atomOwner ⟨9513,by decide⟩) (atomSpan ⟨9513,by decide⟩) (atomLeft ⟨9513,by decide⟩) (atomRight ⟨9513,by decide⟩) := by
  have hs : atomSpan ⟨9513,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9513,by decide⟩ = (⟨1138690413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9513,by decide⟩ = (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9513_0_0j0
  · exact n9513_0_0j1
  · exact n9513_0_0j2
  · exact n9513_0_0j3
  · exact n9513_0_0j4
  · exact n9513_0_0j5
  · exact n9513_0_0j6
  · exact n9513_0_0j7
  · exact n9513_0_0j8
  · exact n9513_0_0j9
  · exact n9513_0_0j10
private theorem n9514_0_0j0 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t0
private theorem n9514_0_0j1 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t1
private theorem n9514_0_0j2 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t2
private theorem n9514_0_0j3 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t3
private theorem n9514_0_0j5 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t5
private theorem n9514_0_0j6 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9514_0_0v (fun _ => activeSpan135) n9514_0_0t6
private theorem n9514_0_0j7 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t7
private theorem n9514_0_0j8 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t8
private theorem n9514_0_0j9 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9514_0_0v (by simp) n9514_0_0t9
private theorem n9514_0_0j4 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9514_valid endpointValue9515_valid endpointPass9514_4
private theorem n9514_0_0j10 : SpanFeatureComponent (atomOwner ⟨9514,by decide⟩) 135 (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9514_valid endpointValue9515_valid endpointPass9514_10
theorem atomReplay9514 : Numerics.SpanFeatureBounds (atomOwner ⟨9514,by decide⟩) (atomSpan ⟨9514,by decide⟩) (atomLeft ⟨9514,by decide⟩) (atomRight ⟨9514,by decide⟩) := by
  have hs : atomSpan ⟨9514,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9514,by decide⟩ = (⟨3843129151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9514,by decide⟩ = (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9514_0_0j0
  · exact n9514_0_0j1
  · exact n9514_0_0j2
  · exact n9514_0_0j3
  · exact n9514_0_0j4
  · exact n9514_0_0j5
  · exact n9514_0_0j6
  · exact n9514_0_0j7
  · exact n9514_0_0j8
  · exact n9514_0_0j9
  · exact n9514_0_0j10
private theorem n9515_0_0j0 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t0
private theorem n9515_0_0j1 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t1
private theorem n9515_0_0j2 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t2
private theorem n9515_0_0j3 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t3
private theorem n9515_0_0j5 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t5
private theorem n9515_0_0j6 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9515_0_0v (fun _ => activeSpan135) n9515_0_0t6
private theorem n9515_0_0j7 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t7
private theorem n9515_0_0j8 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t8
private theorem n9515_0_0j9 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9515_0_0v (by simp) n9515_0_0t9
private theorem n9515_0_0j4 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9515_valid endpointValue9516_valid endpointPass9515_4
private theorem n9515_0_0j10 : SpanFeatureComponent (atomOwner ⟨9515,by decide⟩) 135 (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) (⟨17792717,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9515_valid endpointValue9516_valid endpointPass9515_10
theorem atomReplay9515 : Numerics.SpanFeatureBounds (atomOwner ⟨9515,by decide⟩) (atomSpan ⟨9515,by decide⟩) (atomLeft ⟨9515,by decide⟩) (atomRight ⟨9515,by decide⟩) := by
  have hs : atomSpan ⟨9515,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9515,by decide⟩ = (⟨6149084897,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9515,by decide⟩ = (⟨17792717,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9515_0_0j0
  · exact n9515_0_0j1
  · exact n9515_0_0j2
  · exact n9515_0_0j3
  · exact n9515_0_0j4
  · exact n9515_0_0j5
  · exact n9515_0_0j6
  · exact n9515_0_0j7
  · exact n9515_0_0j8
  · exact n9515_0_0j9
  · exact n9515_0_0j10
private theorem n9516_0_0j0 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t0
private theorem n9516_0_0j1 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t1
private theorem n9516_0_0j2 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t2
private theorem n9516_0_0j3 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t3
private theorem n9516_0_0j5 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t5
private theorem n9516_0_0j6 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9516_0_0v (fun _ => activeSpan135) n9516_0_0t6
private theorem n9516_0_0j7 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t7
private theorem n9516_0_0j8 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t8
private theorem n9516_0_0j9 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9516_0_0v (by simp) n9516_0_0t9
private theorem n9516_0_0j4 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9516_valid endpointValue9517_valid endpointPass9516_4
private theorem n9516_0_0j10 : SpanFeatureComponent (atomOwner ⟨9516,by decide⟩) 135 (⟨17792717,26214400,by decide,by decide⟩ : ℚ) (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9516_valid endpointValue9517_valid endpointPass9516_10
theorem atomReplay9516 : Numerics.SpanFeatureBounds (atomOwner ⟨9516,by decide⟩) (atomSpan ⟨9516,by decide⟩) (atomLeft ⟨9516,by decide⟩) (atomRight ⟨9516,by decide⟩) := by
  have hs : atomSpan ⟨9516,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9516,by decide⟩ = (⟨17792717,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9516,by decide⟩ = (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9516_0_0j0
  · exact n9516_0_0j1
  · exact n9516_0_0j2
  · exact n9516_0_0j3
  · exact n9516_0_0j4
  · exact n9516_0_0j5
  · exact n9516_0_0j6
  · exact n9516_0_0j7
  · exact n9516_0_0j8
  · exact n9516_0_0j9
  · exact n9516_0_0j10
private theorem n9517_0_0j0 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t0
private theorem n9517_0_0j1 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t1
private theorem n9517_0_0j2 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t2
private theorem n9517_0_0j3 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t3
private theorem n9517_0_0j5 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t5
private theorem n9517_0_0j6 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9517_0_0v (fun _ => activeSpan135) n9517_0_0t6
private theorem n9517_0_0j7 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t7
private theorem n9517_0_0j8 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t8
private theorem n9517_0_0j9 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9517_0_0v (by simp) n9517_0_0t9
private theorem n9517_0_0j4 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9517_valid endpointValue9518_valid endpointPass9517_4
private theorem n9517_0_0j10 : SpanFeatureComponent (atomOwner ⟨9517,by decide⟩) 135 (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9517_valid endpointValue9518_valid endpointPass9517_10
theorem atomReplay9517 : Numerics.SpanFeatureBounds (atomOwner ⟨9517,by decide⟩) (atomSpan ⟨9517,by decide⟩) (atomLeft ⟨9517,by decide⟩) (atomRight ⟨9517,by decide⟩) := by
  have hs : atomSpan ⟨9517,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9517,by decide⟩ = (⟨1229848187,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9517,by decide⟩ = (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9517_0_0j0
  · exact n9517_0_0j1
  · exact n9517_0_0j2
  · exact n9517_0_0j3
  · exact n9517_0_0j4
  · exact n9517_0_0j5
  · exact n9517_0_0j6
  · exact n9517_0_0j7
  · exact n9517_0_0j8
  · exact n9517_0_0j9
  · exact n9517_0_0j10
private theorem n9518_0_0j0 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t0
private theorem n9518_0_0j1 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t1
private theorem n9518_0_0j2 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t2
private theorem n9518_0_0j3 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t3
private theorem n9518_0_0j5 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t5
private theorem n9518_0_0j6 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9518_0_0v (fun _ => activeSpan135) n9518_0_0t6
private theorem n9518_0_0j7 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t7
private theorem n9518_0_0j8 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t8
private theorem n9518_0_0j9 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9518_0_0v (by simp) n9518_0_0t9
private theorem n9518_0_0j4 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9518_valid endpointValue9519_valid endpointPass9518_4
private theorem n9518_0_0j10 : SpanFeatureComponent (atomOwner ⟨9518,by decide⟩) 135 (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9518_valid endpointValue9519_valid endpointPass9518_10
theorem atomReplay9518 : Numerics.SpanFeatureBounds (atomOwner ⟨9518,by decide⟩) (atomSpan ⟨9518,by decide⟩) (atomLeft ⟨9518,by decide⟩) (atomRight ⟨9518,by decide⟩) := by
  have hs : atomSpan ⟨9518,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9518,by decide⟩ = (⟨3843324197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9518,by decide⟩ = (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9518_0_0j0
  · exact n9518_0_0j1
  · exact n9518_0_0j2
  · exact n9518_0_0j3
  · exact n9518_0_0j4
  · exact n9518_0_0j5
  · exact n9518_0_0j6
  · exact n9518_0_0j7
  · exact n9518_0_0j8
  · exact n9518_0_0j9
  · exact n9518_0_0j10
private theorem n9519_0_0j0 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t0
private theorem n9519_0_0j1 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t1
private theorem n9519_0_0j2 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t2
private theorem n9519_0_0j3 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t3
private theorem n9519_0_0j5 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t5
private theorem n9519_0_0j6 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9519_0_0v (fun _ => activeSpan135) n9519_0_0t6
private theorem n9519_0_0j7 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t7
private theorem n9519_0_0j8 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t8
private theorem n9519_0_0j9 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9519_0_0v (by simp) n9519_0_0t9
private theorem n9519_0_0j4 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9519_valid endpointValue9520_valid endpointPass9519_4
private theorem n9519_0_0j10 : SpanFeatureComponent (atomOwner ⟨9519,by decide⟩) 135 (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) (⟨12010691,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9519_valid endpointValue9520_valid endpointPass9519_10
theorem atomReplay9519 : Numerics.SpanFeatureBounds (atomOwner ⟨9519,by decide⟩) (atomSpan ⟨9519,by decide⟩) (atomLeft ⟨9519,by decide⟩) (atomRight ⟨9519,by decide⟩) := by
  have hs : atomSpan ⟨9519,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9519,by decide⟩ = (⟨1138777099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9519,by decide⟩ = (⟨12010691,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9519_0_0j0
  · exact n9519_0_0j1
  · exact n9519_0_0j2
  · exact n9519_0_0j3
  · exact n9519_0_0j4
  · exact n9519_0_0j5
  · exact n9519_0_0j6
  · exact n9519_0_0j7
  · exact n9519_0_0j8
  · exact n9519_0_0j9
  · exact n9519_0_0j10
private theorem n9520_0_0j0 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t0
private theorem n9520_0_0j1 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t1
private theorem n9520_0_0j2 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t2
private theorem n9520_0_0j3 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t3
private theorem n9520_0_0j5 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t5
private theorem n9520_0_0j6 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9520_0_0v (fun _ => activeSpan135) n9520_0_0t6
private theorem n9520_0_0j7 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t7
private theorem n9520_0_0j8 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t8
private theorem n9520_0_0j9 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9520_0_0v (by simp) n9520_0_0t9
private theorem n9520_0_0j4 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9520_valid endpointValue9521_valid endpointPass9520_4
private theorem n9520_0_0j10 : SpanFeatureComponent (atomOwner ⟨9520,by decide⟩) 135 (⟨12010691,17694720,by decide,by decide⟩ : ℚ) (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9520_valid endpointValue9521_valid endpointPass9520_10
theorem atomReplay9520 : Numerics.SpanFeatureBounds (atomOwner ⟨9520,by decide⟩) (atomSpan ⟨9520,by decide⟩) (atomLeft ⟨9520,by decide⟩) (atomRight ⟨9520,by decide⟩) := by
  have hs : atomSpan ⟨9520,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9520,by decide⟩ = (⟨12010691,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9520,by decide⟩ = (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9520_0_0j0
  · exact n9520_0_0j1
  · exact n9520_0_0j2
  · exact n9520_0_0j3
  · exact n9520_0_0j4
  · exact n9520_0_0j5
  · exact n9520_0_0j6
  · exact n9520_0_0j7
  · exact n9520_0_0j8
  · exact n9520_0_0j9
  · exact n9520_0_0j10
private theorem n9521_0_0j0 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t0
private theorem n9521_0_0j1 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t1
private theorem n9521_0_0j2 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t2
private theorem n9521_0_0j3 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t3
private theorem n9521_0_0j5 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t5
private theorem n9521_0_0j6 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9521_0_0v (fun _ => activeSpan135) n9521_0_0t6
private theorem n9521_0_0j7 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t7
private theorem n9521_0_0j8 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t8
private theorem n9521_0_0j9 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9521_0_0v (by simp) n9521_0_0t9
private theorem n9521_0_0j4 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9521_valid endpointValue9522_valid endpointPass9521_4
private theorem n9521_0_0j10 : SpanFeatureComponent (atomOwner ⟨9521,by decide⟩) 135 (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) (⟨28470501,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9521_valid endpointValue9522_valid endpointPass9521_10
theorem atomReplay9521 : Numerics.SpanFeatureBounds (atomOwner ⟨9521,by decide⟩) (atomSpan ⟨9521,by decide⟩) (atomLeft ⟨9521,by decide⟩) (atomRight ⟨9521,by decide⟩) := by
  have hs : atomSpan ⟨9521,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9521,by decide⟩ = (⟨30747755431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9521,by decide⟩ = (⟨28470501,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9521_0_0j0
  · exact n9521_0_0j1
  · exact n9521_0_0j2
  · exact n9521_0_0j3
  · exact n9521_0_0j4
  · exact n9521_0_0j5
  · exact n9521_0_0j6
  · exact n9521_0_0j7
  · exact n9521_0_0j8
  · exact n9521_0_0j9
  · exact n9521_0_0j10
private theorem n9522_0_0j0 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t0
private theorem n9522_0_0j1 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t1
private theorem n9522_0_0j2 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t2
private theorem n9522_0_0j3 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t3
private theorem n9522_0_0j5 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t5
private theorem n9522_0_0j6 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9522_0_0v (fun _ => activeSpan135) n9522_0_0t6
private theorem n9522_0_0j7 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t7
private theorem n9522_0_0j8 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t8
private theorem n9522_0_0j9 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9522_0_0v (by simp) n9522_0_0t9
private theorem n9522_0_0j4 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9522_valid endpointValue9523_valid endpointPass9522_4
private theorem n9522_0_0j10 : SpanFeatureComponent (atomOwner ⟨9522,by decide⟩) 135 (⟨28470501,41943040,by decide,by decide⟩ : ℚ) (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9522_valid endpointValue9523_valid endpointPass9522_10
theorem atomReplay9522 : Numerics.SpanFeatureBounds (atomOwner ⟨9522,by decide⟩) (atomSpan ⟨9522,by decide⟩) (atomLeft ⟨9522,by decide⟩) (atomRight ⟨9522,by decide⟩) := by
  have hs : atomSpan ⟨9522,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9522,by decide⟩ = (⟨28470501,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9522,by decide⟩ = (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9522_0_0j0
  · exact n9522_0_0j1
  · exact n9522_0_0j2
  · exact n9522_0_0j3
  · exact n9522_0_0j4
  · exact n9522_0_0j5
  · exact n9522_0_0j6
  · exact n9522_0_0j7
  · exact n9522_0_0j8
  · exact n9522_0_0j9
  · exact n9522_0_0j10
private theorem n9523_0_0j0 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t0
private theorem n9523_0_0j1 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t1
private theorem n9523_0_0j2 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t2
private theorem n9523_0_0j3 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t3
private theorem n9523_0_0j5 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t5
private theorem n9523_0_0j6 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9523_0_0v (fun _ => activeSpan135) n9523_0_0t6
private theorem n9523_0_0j7 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t7
private theorem n9523_0_0j8 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t8
private theorem n9523_0_0j9 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9523_0_0v (by simp) n9523_0_0t9
private theorem n9523_0_0j4 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9523_valid endpointValue9524_valid endpointPass9523_4
private theorem n9523_0_0j10 : SpanFeatureComponent (atomOwner ⟨9523,by decide⟩) 135 (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) (⟨480451717,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9523_valid endpointValue9524_valid endpointPass9523_10
theorem atomReplay9523 : Numerics.SpanFeatureBounds (atomOwner ⟨9523,by decide⟩) (atomSpan ⟨9523,by decide⟩) (atomLeft ⟨9523,by decide⟩) (atomRight ⟨9523,by decide⟩) := by
  have hs : atomSpan ⟨9523,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9523,by decide⟩ = (⟨30748525901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9523,by decide⟩ = (⟨480451717,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9523_0_0j0
  · exact n9523_0_0j1
  · exact n9523_0_0j2
  · exact n9523_0_0j3
  · exact n9523_0_0j4
  · exact n9523_0_0j5
  · exact n9523_0_0j6
  · exact n9523_0_0j7
  · exact n9523_0_0j8
  · exact n9523_0_0j9
  · exact n9523_0_0j10
private theorem n9524_0_0j0 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t0
private theorem n9524_0_0j1 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t1
private theorem n9524_0_0j2 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t2
private theorem n9524_0_0j3 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t3
private theorem n9524_0_0j5 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t5
private theorem n9524_0_0j6 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9524_0_0v (fun _ => activeSpan135) n9524_0_0t6
private theorem n9524_0_0j7 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t7
private theorem n9524_0_0j8 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t8
private theorem n9524_0_0j9 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9524_0_0v (by simp) n9524_0_0t9
private theorem n9524_0_0j4 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9524_valid endpointValue9525_valid endpointPass9524_4
private theorem n9524_0_0j10 : SpanFeatureComponent (atomOwner ⟨9524,by decide⟩) 135 (⟨480451717,707788800,by decide,by decide⟩ : ℚ) (⟨227772541,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9524_valid endpointValue9525_valid endpointPass9524_10
theorem atomReplay9524 : Numerics.SpanFeatureBounds (atomOwner ⟨9524,by decide⟩) (atomSpan ⟨9524,by decide⟩) (atomLeft ⟨9524,by decide⟩) (atomRight ⟨9524,by decide⟩) := by
  have hs : atomSpan ⟨9524,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9524,by decide⟩ = (⟨480451717,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9524,by decide⟩ = (⟨227772541,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9524_0_0j0
  · exact n9524_0_0j1
  · exact n9524_0_0j2
  · exact n9524_0_0j3
  · exact n9524_0_0j4
  · exact n9524_0_0j5
  · exact n9524_0_0j6
  · exact n9524_0_0j7
  · exact n9524_0_0j8
  · exact n9524_0_0j9
  · exact n9524_0_0j10
private theorem n9525_0_0j0 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t0
private theorem n9525_0_0j1 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t1
private theorem n9525_0_0j2 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t2
private theorem n9525_0_0j3 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t3
private theorem n9525_0_0j5 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t5
private theorem n9525_0_0j6 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9525_0_0v (fun _ => activeSpan135) n9525_0_0t6
private theorem n9525_0_0j7 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t7
private theorem n9525_0_0j8 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t8
private theorem n9525_0_0j9 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9525_0_0v (by simp) n9525_0_0t9
private theorem n9525_0_0j4 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9525_valid endpointValue9526_valid endpointPass9525_4
private theorem n9525_0_0j10 : SpanFeatureComponent (atomOwner ⟨9525,by decide⟩) 135 (⟨227772541,335544320,by decide,by decide⟩ : ℚ) (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9525_valid endpointValue9526_valid endpointPass9525_10
theorem atomReplay9525 : Numerics.SpanFeatureBounds (atomOwner ⟨9525,by decide⟩) (atomSpan ⟨9525,by decide⟩) (atomLeft ⟨9525,by decide⟩) (atomRight ⟨9525,by decide⟩) := by
  have hs : atomSpan ⟨9525,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9525,by decide⟩ = (⟨227772541,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9525,by decide⟩ = (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9525_0_0j0
  · exact n9525_0_0j1
  · exact n9525_0_0j2
  · exact n9525_0_0j3
  · exact n9525_0_0j4
  · exact n9525_0_0j5
  · exact n9525_0_0j6
  · exact n9525_0_0j7
  · exact n9525_0_0j8
  · exact n9525_0_0j9
  · exact n9525_0_0j10
private theorem n9526_0_0j0 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t0
private theorem n9526_0_0j1 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t1
private theorem n9526_0_0j2 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t2
private theorem n9526_0_0j3 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t3
private theorem n9526_0_0j5 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t5
private theorem n9526_0_0j6 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9526_0_0v (fun _ => activeSpan135) n9526_0_0t6
private theorem n9526_0_0j7 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t7
private theorem n9526_0_0j8 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t8
private theorem n9526_0_0j9 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9526_0_0v (by simp) n9526_0_0t9
private theorem n9526_0_0j4 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9526_valid endpointValue9527_valid endpointPass9526_4
private theorem n9526_0_0j10 : SpanFeatureComponent (atomOwner ⟨9526,by decide⟩) 135 (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9526_valid endpointValue9527_valid endpointPass9526_10
theorem atomReplay9526 : Numerics.SpanFeatureBounds (atomOwner ⟨9526,by decide⟩) (atomSpan ⟨9526,by decide⟩) (atomLeft ⟨9526,by decide⟩) (atomRight ⟨9526,by decide⟩) := by
  have hs : atomSpan ⟨9526,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9526,by decide⟩ = (⟨3843709417,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9526,by decide⟩ = (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9526_0_0j0
  · exact n9526_0_0j1
  · exact n9526_0_0j2
  · exact n9526_0_0j3
  · exact n9526_0_0j4
  · exact n9526_0_0j5
  · exact n9526_0_0j6
  · exact n9526_0_0j7
  · exact n9526_0_0j8
  · exact n9526_0_0j9
  · exact n9526_0_0j10
private theorem n9527_0_0j0 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t0
private theorem n9527_0_0j1 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t1
private theorem n9527_0_0j2 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t2
private theorem n9527_0_0j3 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t3
private theorem n9527_0_0j5 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t5
private theorem n9527_0_0j6 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9527_0_0v (fun _ => activeSpan135) n9527_0_0t6
private theorem n9527_0_0j7 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t7
private theorem n9527_0_0j8 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t8
private theorem n9527_0_0j9 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9527_0_0v (by simp) n9527_0_0t9
private theorem n9527_0_0j4 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9527_valid endpointValue9528_valid endpointPass9527_4
private theorem n9527_0_0j10 : SpanFeatureComponent (atomOwner ⟨9527,by decide⟩) 135 (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) (⟨278053,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9527_valid endpointValue9528_valid endpointPass9527_10
theorem atomReplay9527 : Numerics.SpanFeatureBounds (atomOwner ⟨9527,by decide⟩) (atomSpan ⟨9527,by decide⟩) (atomLeft ⟨9527,by decide⟩) (atomRight ⟨9527,by decide⟩) := by
  have hs : atomSpan ⟨9527,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9527,by decide⟩ = (⟨6150011357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9527,by decide⟩ = (⟨278053,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9527_0_0j0
  · exact n9527_0_0j1
  · exact n9527_0_0j2
  · exact n9527_0_0j3
  · exact n9527_0_0j4
  · exact n9527_0_0j5
  · exact n9527_0_0j6
  · exact n9527_0_0j7
  · exact n9527_0_0j8
  · exact n9527_0_0j9
  · exact n9527_0_0j10
private theorem n9528_0_0j0 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t0
private theorem n9528_0_0j1 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t1
private theorem n9528_0_0j2 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t2
private theorem n9528_0_0j3 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t3
private theorem n9528_0_0j5 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t5
private theorem n9528_0_0j6 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9528_0_0v (fun _ => activeSpan135) n9528_0_0t6
private theorem n9528_0_0j7 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t7
private theorem n9528_0_0j8 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t8
private theorem n9528_0_0j9 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9528_0_0v (by simp) n9528_0_0t9
private theorem n9528_0_0j4 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9528_valid endpointValue9529_valid endpointPass9528_4
private theorem n9528_0_0j10 : SpanFeatureComponent (atomOwner ⟨9528,by decide⟩) 135 (⟨278053,409600,by decide,by decide⟩ : ℚ) (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9528_valid endpointValue9529_valid endpointPass9528_10
theorem atomReplay9528 : Numerics.SpanFeatureBounds (atomOwner ⟨9528,by decide⟩) (atomSpan ⟨9528,by decide⟩) (atomLeft ⟨9528,by decide⟩) (atomRight ⟨9528,by decide⟩) := by
  have hs : atomSpan ⟨9528,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9528,by decide⟩ = (⟨278053,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9528,by decide⟩ = (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9528_0_0j0
  · exact n9528_0_0j1
  · exact n9528_0_0j2
  · exact n9528_0_0j3
  · exact n9528_0_0j4
  · exact n9528_0_0j5
  · exact n9528_0_0j6
  · exact n9528_0_0j7
  · exact n9528_0_0j8
  · exact n9528_0_0j9
  · exact n9528_0_0j10
private theorem n9529_0_0j0 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t0
private theorem n9529_0_0j1 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t1
private theorem n9529_0_0j2 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t2
private theorem n9529_0_0j3 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t3
private theorem n9529_0_0j5 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t5
private theorem n9529_0_0j6 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9529_0_0v (fun _ => activeSpan135) n9529_0_0t6
private theorem n9529_0_0j7 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t7
private theorem n9529_0_0j8 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t8
private theorem n9529_0_0j9 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9529_0_0v (by simp) n9529_0_0t9
private theorem n9529_0_0j4 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9529_valid endpointValue9530_valid endpointPass9529_4
private theorem n9529_0_0j10 : SpanFeatureComponent (atomOwner ⟨9529,by decide⟩) 135 (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9529_valid endpointValue9530_valid endpointPass9529_10
theorem atomReplay9529 : Numerics.SpanFeatureBounds (atomOwner ⟨9529,by decide⟩) (atomSpan ⟨9529,by decide⟩) (atomLeft ⟨9529,by decide⟩) (atomRight ⟨9529,by decide⟩) := by
  have hs : atomSpan ⟨9529,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9529,by decide⟩ = (⟨30750817103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9529,by decide⟩ = (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9529_0_0j0
  · exact n9529_0_0j1
  · exact n9529_0_0j2
  · exact n9529_0_0j3
  · exact n9529_0_0j4
  · exact n9529_0_0j5
  · exact n9529_0_0j6
  · exact n9529_0_0j7
  · exact n9529_0_0j8
  · exact n9529_0_0j9
  · exact n9529_0_0j10
private theorem n9530_0_0j0 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t0
private theorem n9530_0_0j1 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t1
private theorem n9530_0_0j2 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t2
private theorem n9530_0_0j3 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t3
private theorem n9530_0_0j5 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t5
private theorem n9530_0_0j6 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9530_0_0v (fun _ => activeSpan135) n9530_0_0t6
private theorem n9530_0_0j7 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t7
private theorem n9530_0_0j8 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t8
private theorem n9530_0_0j9 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9530_0_0v (by simp) n9530_0_0t9
private theorem n9530_0_0j4 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9530_valid endpointValue9531_valid endpointPass9530_4
private theorem n9530_0_0j10 : SpanFeatureComponent (atomOwner ⟨9530,by decide⟩) 135 (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9530_valid endpointValue9531_valid endpointPass9530_10
theorem atomReplay9530 : Numerics.SpanFeatureBounds (atomOwner ⟨9530,by decide⟩) (atomSpan ⟨9530,by decide⟩) (atomLeft ⟨9530,by decide⟩) (atomRight ⟨9530,by decide⟩) := by
  have hs : atomSpan ⟨9530,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9530,by decide⟩ = (⟨768779899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9530,by decide⟩ = (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9530_0_0j0
  · exact n9530_0_0j1
  · exact n9530_0_0j2
  · exact n9530_0_0j3
  · exact n9530_0_0j4
  · exact n9530_0_0j5
  · exact n9530_0_0j6
  · exact n9530_0_0j7
  · exact n9530_0_0j8
  · exact n9530_0_0j9
  · exact n9530_0_0j10
private theorem n9531_0_0j0 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t0
private theorem n9531_0_0j1 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t1
private theorem n9531_0_0j2 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t2
private theorem n9531_0_0j3 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t3
private theorem n9531_0_0j5 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t5
private theorem n9531_0_0j6 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9531_0_0v (fun _ => activeSpan135) n9531_0_0t6
private theorem n9531_0_0j7 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t7
private theorem n9531_0_0j8 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t8
private theorem n9531_0_0j9 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9531_0_0v (by simp) n9531_0_0t9
private theorem n9531_0_0j4 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9531_valid endpointValue9532_valid endpointPass9531_4
private theorem n9531_0_0j10 : SpanFeatureComponent (atomOwner ⟨9531,by decide⟩) 135 (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) (⟨96099847,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9531_valid endpointValue9532_valid endpointPass9531_10
theorem atomReplay9531 : Numerics.SpanFeatureBounds (atomOwner ⟨9531,by decide⟩) (atomSpan ⟨9531,by decide⟩) (atomLeft ⟨9531,by decide⟩) (atomRight ⟨9531,by decide⟩) := by
  have hs : atomSpan ⟨9531,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9531,by decide⟩ = (⟨1138947183,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9531,by decide⟩ = (⟨96099847,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9531_0_0j0
  · exact n9531_0_0j1
  · exact n9531_0_0j2
  · exact n9531_0_0j3
  · exact n9531_0_0j4
  · exact n9531_0_0j5
  · exact n9531_0_0j6
  · exact n9531_0_0j7
  · exact n9531_0_0j8
  · exact n9531_0_0j9
  · exact n9531_0_0j10
private theorem n9532_0_0j0 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t0
private theorem n9532_0_0j1 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t1
private theorem n9532_0_0j2 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t2
private theorem n9532_0_0j3 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t3
private theorem n9532_0_0j5 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t5
private theorem n9532_0_0j6 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9532_0_0v (fun _ => activeSpan135) n9532_0_0t6
private theorem n9532_0_0j7 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t7
private theorem n9532_0_0j8 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t8
private theorem n9532_0_0j9 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9532_0_0v (by simp) n9532_0_0t9
private theorem n9532_0_0j4 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9532_valid endpointValue9533_valid endpointPass9532_4
private theorem n9532_0_0j10 : SpanFeatureComponent (atomOwner ⟨9532,by decide⟩) 135 (⟨96099847,141557760,by decide,by decide⟩ : ℚ) (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9532_valid endpointValue9533_valid endpointPass9532_10
theorem atomReplay9532 : Numerics.SpanFeatureBounds (atomOwner ⟨9532,by decide⟩) (atomSpan ⟨9532,by decide⟩) (atomLeft ⟨9532,by decide⟩) (atomRight ⟨9532,by decide⟩) := by
  have hs : atomSpan ⟨9532,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9532,by decide⟩ = (⟨96099847,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9532,by decide⟩ = (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9532_0_0j0
  · exact n9532_0_0j1
  · exact n9532_0_0j2
  · exact n9532_0_0j3
  · exact n9532_0_0j4
  · exact n9532_0_0j5
  · exact n9532_0_0j6
  · exact n9532_0_0j7
  · exact n9532_0_0j8
  · exact n9532_0_0j9
  · exact n9532_0_0j10
private theorem n9533_0_0j0 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t0
private theorem n9533_0_0j1 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t1
private theorem n9533_0_0j2 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t2
private theorem n9533_0_0j3 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t3
private theorem n9533_0_0j5 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t5
private theorem n9533_0_0j6 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9533_0_0v (fun _ => activeSpan135) n9533_0_0t6
private theorem n9533_0_0j7 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t7
private theorem n9533_0_0j8 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t8
private theorem n9533_0_0j9 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9533_0_0v (by simp) n9533_0_0t9
private theorem n9533_0_0j4 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9533_valid endpointValue9534_valid endpointPass9533_4
private theorem n9533_0_0j10 : SpanFeatureComponent (atomOwner ⟨9533,by decide⟩) 135 (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) (⟨142373623,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9533_valid endpointValue9534_valid endpointPass9533_10
theorem atomReplay9533 : Numerics.SpanFeatureBounds (atomOwner ⟨9533,by decide⟩) (atomSpan ⟨9533,by decide⟩) (atomLeft ⟨9533,by decide⟩) (atomRight ⟨9533,by decide⟩) := by
  have hs : atomSpan ⟨9533,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9533,by decide⟩ = (⟨30752327251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9533,by decide⟩ = (⟨142373623,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9533_0_0j0
  · exact n9533_0_0j1
  · exact n9533_0_0j2
  · exact n9533_0_0j3
  · exact n9533_0_0j4
  · exact n9533_0_0j5
  · exact n9533_0_0j6
  · exact n9533_0_0j7
  · exact n9533_0_0j8
  · exact n9533_0_0j9
  · exact n9533_0_0j10
private theorem n9534_0_0j0 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t0
private theorem n9534_0_0j1 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t1
private theorem n9534_0_0j2 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t2
private theorem n9534_0_0j3 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t3
private theorem n9534_0_0j5 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t5
private theorem n9534_0_0j6 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9534_0_0v (fun _ => activeSpan135) n9534_0_0t6
private theorem n9534_0_0j7 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t7
private theorem n9534_0_0j8 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t8
private theorem n9534_0_0j9 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9534_0_0v (by simp) n9534_0_0t9
private theorem n9534_0_0j4 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9534_valid endpointValue9535_valid endpointPass9534_4
private theorem n9534_0_0j10 : SpanFeatureComponent (atomOwner ⟨9534,by decide⟩) 135 (⟨142373623,209715200,by decide,by decide⟩ : ℚ) (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9534_valid endpointValue9535_valid endpointPass9534_10
theorem atomReplay9534 : Numerics.SpanFeatureBounds (atomOwner ⟨9534,by decide⟩) (atomSpan ⟨9534,by decide⟩) (atomLeft ⟨9534,by decide⟩) (atomRight ⟨9534,by decide⟩) := by
  have hs : atomSpan ⟨9534,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9534,by decide⟩ = (⟨142373623,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9534,by decide⟩ = (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9534_0_0j0
  · exact n9534_0_0j1
  · exact n9534_0_0j2
  · exact n9534_0_0j3
  · exact n9534_0_0j4
  · exact n9534_0_0j5
  · exact n9534_0_0j6
  · exact n9534_0_0j7
  · exact n9534_0_0j8
  · exact n9534_0_0j9
  · exact n9534_0_0j10
private theorem n9535_0_0j0 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t0
private theorem n9535_0_0j1 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t1
private theorem n9535_0_0j2 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t2
private theorem n9535_0_0j3 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t3
private theorem n9535_0_0j5 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t5
private theorem n9535_0_0j6 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9535_0_0v (fun _ => activeSpan135) n9535_0_0t6
private theorem n9535_0_0j7 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t7
private theorem n9535_0_0j8 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t8
private theorem n9535_0_0j9 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9535_0_0v (by simp) n9535_0_0t9
private theorem n9535_0_0j4 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9535_valid endpointValue9536_valid endpointPass9535_4
private theorem n9535_0_0j10 : SpanFeatureComponent (atomOwner ⟨9535,by decide⟩) 135 (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) (⟨60065333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9535_valid endpointValue9536_valid endpointPass9535_10
theorem atomReplay9535 : Numerics.SpanFeatureBounds (atomOwner ⟨9535,by decide⟩) (atomSpan ⟨9535,by decide⟩) (atomLeft ⟨9535,by decide⟩) (atomRight ⟨9535,by decide⟩) := by
  have hs : atomSpan ⟨9535,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9535,by decide⟩ = (⟨6150615397,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9535,by decide⟩ = (⟨60065333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9535_0_0j0
  · exact n9535_0_0j1
  · exact n9535_0_0j2
  · exact n9535_0_0j3
  · exact n9535_0_0j4
  · exact n9535_0_0j5
  · exact n9535_0_0j6
  · exact n9535_0_0j7
  · exact n9535_0_0j8
  · exact n9535_0_0j9
  · exact n9535_0_0j10

theorem replayPart297 : CoversIndices AtomReplayed 9504 9536 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9504 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9504
  · intro h
    exact atomReplay9505
  · intro h
    exact atomReplay9506
  · intro h
    exact atomReplay9507
  · intro h
    exact atomReplay9508
  · intro h
    exact atomReplay9509
  · intro h
    exact atomReplay9510
  · intro h
    exact atomReplay9511
  · intro h
    exact atomReplay9512
  · intro h
    exact atomReplay9513
  · intro h
    exact atomReplay9514
  · intro h
    exact atomReplay9515
  · intro h
    exact atomReplay9516
  · intro h
    exact atomReplay9517
  · intro h
    exact atomReplay9518
  · intro h
    exact atomReplay9519
  · intro h
    exact atomReplay9520
  · intro h
    exact atomReplay9521
  · intro h
    exact atomReplay9522
  · intro h
    exact atomReplay9523
  · intro h
    exact atomReplay9524
  · intro h
    exact atomReplay9525
  · intro h
    exact atomReplay9526
  · intro h
    exact atomReplay9527
  · intro h
    exact atomReplay9528
  · intro h
    exact atomReplay9529
  · intro h
    exact atomReplay9530
  · intro h
    exact atomReplay9531
  · intro h
    exact atomReplay9532
  · intro h
    exact atomReplay9533
  · intro h
    exact atomReplay9534
  · intro h
    exact atomReplay9535
end Frankl.CertificateFeature
