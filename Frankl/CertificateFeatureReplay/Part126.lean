import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part126
import Frankl.CertificateFeatureReplay.Part124
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4032_0_0j0 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t0
private theorem n4032_0_0j1 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t1
private theorem n4032_0_0j2 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t2
private theorem n4032_0_0j3 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t3
private theorem n4032_0_0j5 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t5
private theorem n4032_0_0j6 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4032_0_0v (fun _ => activeSpan126) n4032_0_0t6
private theorem n4032_0_0j7 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t7
private theorem n4032_0_0j8 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t8
private theorem n4032_0_0j9 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4032_0_0v (by simp) n4032_0_0t9
private theorem n4032_0_0j4 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4032_valid endpointValue4033_valid endpointPass4032_4
private theorem n4032_0_0j10 : SpanFeatureComponent (atomOwner ⟨4032,by decide⟩) 126 (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) (⟨56072143,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4032_valid endpointValue4033_valid endpointPass4032_10
theorem atomReplay4032 : Numerics.SpanFeatureBounds (atomOwner ⟨4032,by decide⟩) (atomSpan ⟨4032,by decide⟩) (atomLeft ⟨4032,by decide⟩) (atomRight ⟨4032,by decide⟩) := by
  have hs : atomSpan ⟨4032,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4032,by decide⟩ = (⟨1063279627,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4032,by decide⟩ = (⟨56072143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4032_0_0j0
  · exact n4032_0_0j1
  · exact n4032_0_0j2
  · exact n4032_0_0j3
  · exact n4032_0_0j4
  · exact n4032_0_0j5
  · exact n4032_0_0j6
  · exact n4032_0_0j7
  · exact n4032_0_0j8
  · exact n4032_0_0j9
  · exact n4032_0_0j10
private theorem n4033_0_0j0 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t0
private theorem n4033_0_0j1 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t1
private theorem n4033_0_0j2 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t2
private theorem n4033_0_0j3 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t3
private theorem n4033_0_0j5 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t5
private theorem n4033_0_0j6 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4033_0_0v (fun _ => activeSpan126) n4033_0_0t6
private theorem n4033_0_0j7 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t7
private theorem n4033_0_0j8 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t8
private theorem n4033_0_0j9 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4033_0_0v (by simp) n4033_0_0t9
private theorem n4033_0_0j4 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4033_valid endpointValue4034_valid endpointPass4033_4
private theorem n4033_0_0j10 : SpanFeatureComponent (atomOwner ⟨4033,by decide⟩) 126 (⟨56072143,88473600,by decide,by decide⟩ : ℚ) (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4033_valid endpointValue4034_valid endpointPass4033_10
theorem atomReplay4033 : Numerics.SpanFeatureBounds (atomOwner ⟨4033,by decide⟩) (atomSpan ⟨4033,by decide⟩) (atomLeft ⟨4033,by decide⟩) (atomRight ⟨4033,by decide⟩) := by
  have hs : atomSpan ⟨4033,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4033,by decide⟩ = (⟨56072143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4033,by decide⟩ = (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4033_0_0j0
  · exact n4033_0_0j1
  · exact n4033_0_0j2
  · exact n4033_0_0j3
  · exact n4033_0_0j4
  · exact n4033_0_0j5
  · exact n4033_0_0j6
  · exact n4033_0_0j7
  · exact n4033_0_0j8
  · exact n4033_0_0j9
  · exact n4033_0_0j10
private theorem n4034_0_0j0 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t0
private theorem n4034_0_0j1 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t1
private theorem n4034_0_0j2 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t2
private theorem n4034_0_0j3 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t3
private theorem n4034_0_0j5 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t5
private theorem n4034_0_0j6 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4034_0_0v (fun _ => activeSpan126) n4034_0_0t6
private theorem n4034_0_0j7 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t7
private theorem n4034_0_0j8 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t8
private theorem n4034_0_0j9 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4034_0_0v (by simp) n4034_0_0t9
private theorem n4034_0_0j4 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4034_valid endpointValue4035_valid endpointPass4034_4
private theorem n4034_0_0j10 : SpanFeatureComponent (atomOwner ⟨4034,by decide⟩) 126 (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) (⟨132915321,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4034_valid endpointValue4035_valid endpointPass4034_10
theorem atomReplay4034 : Numerics.SpanFeatureBounds (atomOwner ⟨4034,by decide⟩) (atomSpan ⟨4034,by decide⟩) (atomLeft ⟨4034,by decide⟩) (atomRight ⟨4034,by decide⟩) := by
  have hs : atomSpan ⟨4034,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4034,by decide⟩ = (⟨28709323687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4034,by decide⟩ = (⟨132915321,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4034_0_0j0
  · exact n4034_0_0j1
  · exact n4034_0_0j2
  · exact n4034_0_0j3
  · exact n4034_0_0j4
  · exact n4034_0_0j5
  · exact n4034_0_0j6
  · exact n4034_0_0j7
  · exact n4034_0_0j8
  · exact n4034_0_0j9
  · exact n4034_0_0j10
private theorem n4035_0_0j0 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t0
private theorem n4035_0_0j1 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t1
private theorem n4035_0_0j2 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t2
private theorem n4035_0_0j3 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t3
private theorem n4035_0_0j5 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t5
private theorem n4035_0_0j6 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4035_0_0v (fun _ => activeSpan126) n4035_0_0t6
private theorem n4035_0_0j7 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t7
private theorem n4035_0_0j8 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t8
private theorem n4035_0_0j9 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4035_0_0v (by simp) n4035_0_0t9
private theorem n4035_0_0j4 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4035_valid endpointValue4036_valid endpointPass4035_4
private theorem n4035_0_0j10 : SpanFeatureComponent (atomOwner ⟨4035,by decide⟩) 126 (⟨132915321,209715200,by decide,by decide⟩ : ℚ) (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4035_valid endpointValue4036_valid endpointPass4035_10
theorem atomReplay4035 : Numerics.SpanFeatureBounds (atomOwner ⟨4035,by decide⟩) (atomSpan ⟨4035,by decide⟩) (atomLeft ⟨4035,by decide⟩) (atomRight ⟨4035,by decide⟩) := by
  have hs : atomSpan ⟨4035,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4035,by decide⟩ = (⟨132915321,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4035,by decide⟩ = (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4035_0_0j0
  · exact n4035_0_0j1
  · exact n4035_0_0j2
  · exact n4035_0_0j3
  · exact n4035_0_0j4
  · exact n4035_0_0j5
  · exact n4035_0_0j6
  · exact n4035_0_0j7
  · exact n4035_0_0j8
  · exact n4035_0_0j9
  · exact n4035_0_0j10
private theorem n4036_0_0j0 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t0
private theorem n4036_0_0j1 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t1
private theorem n4036_0_0j2 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t2
private theorem n4036_0_0j3 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t3
private theorem n4036_0_0j5 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t5
private theorem n4036_0_0j6 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4036_0_0v (fun _ => activeSpan126) n4036_0_0t6
private theorem n4036_0_0j7 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t7
private theorem n4036_0_0j8 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t8
private theorem n4036_0_0j9 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4036_0_0v (by simp) n4036_0_0t9
private theorem n4036_0_0j4 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4036_valid endpointValue4037_valid endpointPass4036_4
private theorem n4036_0_0j10 : SpanFeatureComponent (atomOwner ⟨4036,by decide⟩) 126 (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) (⟨448601221,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4036_valid endpointValue4037_valid endpointPass4036_10
theorem atomReplay4036 : Numerics.SpanFeatureBounds (atomOwner ⟨4036,by decide⟩) (atomSpan ⟨4036,by decide⟩) (atomLeft ⟨4036,by decide⟩) (atomRight ⟨4036,by decide⟩) := by
  have hs : atomSpan ⟨4036,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4036,by decide⟩ = (⟨28710094157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4036,by decide⟩ = (⟨448601221,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4036_0_0j0
  · exact n4036_0_0j1
  · exact n4036_0_0j2
  · exact n4036_0_0j3
  · exact n4036_0_0j4
  · exact n4036_0_0j5
  · exact n4036_0_0j6
  · exact n4036_0_0j7
  · exact n4036_0_0j8
  · exact n4036_0_0j9
  · exact n4036_0_0j10
private theorem n4037_0_0j0 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t0
private theorem n4037_0_0j1 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t1
private theorem n4037_0_0j2 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t2
private theorem n4037_0_0j3 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t3
private theorem n4037_0_0j5 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t5
private theorem n4037_0_0j6 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4037_0_0v (fun _ => activeSpan126) n4037_0_0t6
private theorem n4037_0_0j7 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t7
private theorem n4037_0_0j8 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t8
private theorem n4037_0_0j9 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4037_0_0v (by simp) n4037_0_0t9
private theorem n4037_0_0j4 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4037_valid endpointValue4038_valid endpointPass4037_4
private theorem n4037_0_0j10 : SpanFeatureComponent (atomOwner ⟨4037,by decide⟩) 126 (⟨448601221,707788800,by decide,by decide⟩ : ℚ) (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4037_valid endpointValue4038_valid endpointPass4037_10
theorem atomReplay4037 : Numerics.SpanFeatureBounds (atomOwner ⟨4037,by decide⟩) (atomSpan ⟨4037,by decide⟩) (atomLeft ⟨4037,by decide⟩) (atomRight ⟨4037,by decide⟩) := by
  have hs : atomSpan ⟨4037,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4037,by decide⟩ = (⟨448601221,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4037,by decide⟩ = (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4037_0_0j0
  · exact n4037_0_0j1
  · exact n4037_0_0j2
  · exact n4037_0_0j3
  · exact n4037_0_0j4
  · exact n4037_0_0j5
  · exact n4037_0_0j6
  · exact n4037_0_0j7
  · exact n4037_0_0j8
  · exact n4037_0_0j9
  · exact n4037_0_0j10
private theorem n4038_0_0j0 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t0
private theorem n4038_0_0j1 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t1
private theorem n4038_0_0j2 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t2
private theorem n4038_0_0j3 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t3
private theorem n4038_0_0j5 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t5
private theorem n4038_0_0j6 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4038_0_0v (fun _ => activeSpan126) n4038_0_0t6
private theorem n4038_0_0j7 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t7
private theorem n4038_0_0j8 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t8
private theorem n4038_0_0j9 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4038_0_0v (by simp) n4038_0_0t9
private theorem n4038_0_0j4 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4038_valid endpointValue4039_valid endpointPass4038_4
private theorem n4038_0_0j10 : SpanFeatureComponent (atomOwner ⟨4038,by decide⟩) 126 (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4038_valid endpointValue4039_valid endpointPass4038_10
theorem atomReplay4038 : Numerics.SpanFeatureBounds (atomOwner ⟨4038,by decide⟩) (atomSpan ⟨4038,by decide⟩) (atomLeft ⟨4038,by decide⟩) (atomRight ⟨4038,by decide⟩) := by
  have hs : atomSpan ⟨4038,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4038,by decide⟩ = (⟨1063365233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4038,by decide⟩ = (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4038_0_0j0
  · exact n4038_0_0j1
  · exact n4038_0_0j2
  · exact n4038_0_0j3
  · exact n4038_0_0j4
  · exact n4038_0_0j5
  · exact n4038_0_0j6
  · exact n4038_0_0j7
  · exact n4038_0_0j8
  · exact n4038_0_0j9
  · exact n4038_0_0j10
private theorem n4039_0_0j0 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t0
private theorem n4039_0_0j1 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t1
private theorem n4039_0_0j2 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t2
private theorem n4039_0_0j3 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t3
private theorem n4039_0_0j5 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t5
private theorem n4039_0_0j6 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4039_0_0v (fun _ => activeSpan126) n4039_0_0t6
private theorem n4039_0_0j7 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t7
private theorem n4039_0_0j8 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t8
private theorem n4039_0_0j9 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4039_0_0v (by simp) n4039_0_0t9
private theorem n4039_0_0j4 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4039_valid endpointValue4040_valid endpointPass4039_4
private theorem n4039_0_0j10 : SpanFeatureComponent (atomOwner ⟨4039,by decide⟩) 126 (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4039_valid endpointValue4040_valid endpointPass4039_10
theorem atomReplay4039 : Numerics.SpanFeatureBounds (atomOwner ⟨4039,by decide⟩) (atomSpan ⟨4039,by decide⟩) (atomLeft ⟨4039,by decide⟩) (atomRight ⟨4039,by decide⟩) := by
  have hs : atomSpan ⟨4039,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4039,by decide⟩ = (⟨3588905449,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4039,by decide⟩ = (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4039_0_0j0
  · exact n4039_0_0j1
  · exact n4039_0_0j2
  · exact n4039_0_0j3
  · exact n4039_0_0j4
  · exact n4039_0_0j5
  · exact n4039_0_0j6
  · exact n4039_0_0j7
  · exact n4039_0_0j8
  · exact n4039_0_0j9
  · exact n4039_0_0j10
private theorem n4040_0_0j0 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t0
private theorem n4040_0_0j1 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t1
private theorem n4040_0_0j2 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t2
private theorem n4040_0_0j3 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t3
private theorem n4040_0_0j5 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t5
private theorem n4040_0_0j6 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4040_0_0v (fun _ => activeSpan126) n4040_0_0t6
private theorem n4040_0_0j7 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t7
private theorem n4040_0_0j8 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t8
private theorem n4040_0_0j9 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4040_0_0v (by simp) n4040_0_0t9
private theorem n4040_0_0j4 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4040_valid endpointValue4041_valid endpointPass4040_4
private theorem n4040_0_0j10 : SpanFeatureComponent (atomOwner ⟨4040,by decide⟩) 126 (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) (⟨259621,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4040_valid endpointValue4041_valid endpointPass4040_10
theorem atomReplay4040 : Numerics.SpanFeatureBounds (atomOwner ⟨4040,by decide⟩) (atomSpan ⟨4040,by decide⟩) (atomLeft ⟨4040,by decide⟩) (atomRight ⟨4040,by decide⟩) := by
  have hs : atomSpan ⟨4040,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4040,by decide⟩ = (⟨28711625041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4040,by decide⟩ = (⟨259621,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4040_0_0j0
  · exact n4040_0_0j1
  · exact n4040_0_0j2
  · exact n4040_0_0j3
  · exact n4040_0_0j4
  · exact n4040_0_0j5
  · exact n4040_0_0j6
  · exact n4040_0_0j7
  · exact n4040_0_0j8
  · exact n4040_0_0j9
  · exact n4040_0_0j10
private theorem n4041_0_0j0 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t0
private theorem n4041_0_0j1 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t1
private theorem n4041_0_0j2 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t2
private theorem n4041_0_0j3 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t3
private theorem n4041_0_0j5 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t5
private theorem n4041_0_0j6 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4041_0_0v (fun _ => activeSpan126) n4041_0_0t6
private theorem n4041_0_0j7 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t7
private theorem n4041_0_0j8 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t8
private theorem n4041_0_0j9 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4041_0_0v (by simp) n4041_0_0t9
private theorem n4041_0_0j4 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4041_valid endpointValue4042_valid endpointPass4041_4
private theorem n4041_0_0j10 : SpanFeatureComponent (atomOwner ⟨4041,by decide⟩) 126 (⟨259621,409600,by decide,by decide⟩ : ℚ) (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4041_valid endpointValue4042_valid endpointPass4041_10
theorem atomReplay4041 : Numerics.SpanFeatureBounds (atomOwner ⟨4041,by decide⟩) (atomSpan ⟨4041,by decide⟩) (atomLeft ⟨4041,by decide⟩) (atomRight ⟨4041,by decide⟩) := by
  have hs : atomSpan ⟨4041,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4041,by decide⟩ = (⟨259621,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4041,by decide⟩ = (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4041_0_0j0
  · exact n4041_0_0j1
  · exact n4041_0_0j2
  · exact n4041_0_0j3
  · exact n4041_0_0j4
  · exact n4041_0_0j5
  · exact n4041_0_0j6
  · exact n4041_0_0j7
  · exact n4041_0_0j8
  · exact n4041_0_0j9
  · exact n4041_0_0j10
private theorem n4042_0_0j0 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t0
private theorem n4042_0_0j1 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t1
private theorem n4042_0_0j2 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t2
private theorem n4042_0_0j3 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t3
private theorem n4042_0_0j5 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t5
private theorem n4042_0_0j6 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4042_0_0v (fun _ => activeSpan126) n4042_0_0t6
private theorem n4042_0_0j7 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t7
private theorem n4042_0_0j8 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t8
private theorem n4042_0_0j9 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4042_0_0v (by simp) n4042_0_0t9
private theorem n4042_0_0j4 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4042_valid endpointValue4043_valid endpointPass4042_4
private theorem n4042_0_0j10 : SpanFeatureComponent (atomOwner ⟨4042,by decide⟩) 126 (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4042_valid endpointValue4043_valid endpointPass4042_10
theorem atomReplay4042 : Numerics.SpanFeatureBounds (atomOwner ⟨4042,by decide⟩) (atomSpan ⟨4042,by decide⟩) (atomLeft ⟨4042,by decide⟩) (atomRight ⟨4042,by decide⟩) := by
  have hs : atomSpan ⟨4042,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4042,by decide⟩ = (⟨28712385359,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4042,by decide⟩ = (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4042_0_0j0
  · exact n4042_0_0j1
  · exact n4042_0_0j2
  · exact n4042_0_0j3
  · exact n4042_0_0j4
  · exact n4042_0_0j5
  · exact n4042_0_0j6
  · exact n4042_0_0j7
  · exact n4042_0_0j8
  · exact n4042_0_0j9
  · exact n4042_0_0j10
private theorem n4043_0_0j0 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t0
private theorem n4043_0_0j1 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t1
private theorem n4043_0_0j2 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t2
private theorem n4043_0_0j3 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t3
private theorem n4043_0_0j5 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t5
private theorem n4043_0_0j6 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4043_0_0v (fun _ => activeSpan126) n4043_0_0t6
private theorem n4043_0_0j7 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t7
private theorem n4043_0_0j8 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t8
private theorem n4043_0_0j9 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4043_0_0v (by simp) n4043_0_0t9
private theorem n4043_0_0j4 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4043_valid endpointValue4044_valid endpointPass4043_4
private theorem n4043_0_0j10 : SpanFeatureComponent (atomOwner ⟨4043,by decide⟩) 126 (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4043_valid endpointValue4044_valid endpointPass4043_10
theorem atomReplay4043 : Numerics.SpanFeatureBounds (atomOwner ⟨4043,by decide⟩) (atomSpan ⟨4043,by decide⟩) (atomLeft ⟨4043,by decide⟩) (atomRight ⟨4043,by decide⟩) := by
  have hs : atomSpan ⟨4043,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4043,by decide⟩ = (⟨3589095527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4043,by decide⟩ = (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4043_0_0j0
  · exact n4043_0_0j1
  · exact n4043_0_0j2
  · exact n4043_0_0j3
  · exact n4043_0_0j4
  · exact n4043_0_0j5
  · exact n4043_0_0j6
  · exact n4043_0_0j7
  · exact n4043_0_0j8
  · exact n4043_0_0j9
  · exact n4043_0_0j10
private theorem n4044_0_0j0 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t0
private theorem n4044_0_0j1 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t1
private theorem n4044_0_0j2 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t2
private theorem n4044_0_0j3 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t3
private theorem n4044_0_0j5 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t5
private theorem n4044_0_0j6 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4044_0_0v (fun _ => activeSpan126) n4044_0_0t6
private theorem n4044_0_0j7 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t7
private theorem n4044_0_0j8 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t8
private theorem n4044_0_0j9 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4044_0_0v (by simp) n4044_0_0t9
private theorem n4044_0_0j4 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4044_valid endpointValue4045_valid endpointPass4044_4
private theorem n4044_0_0j10 : SpanFeatureComponent (atomOwner ⟨4044,by decide⟩) 126 (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) (⟨448648739,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4044_valid endpointValue4045_valid endpointPass4044_10
theorem atomReplay4044 : Numerics.SpanFeatureBounds (atomOwner ⟨4044,by decide⟩) (atomSpan ⟨4044,by decide⟩) (atomLeft ⟨4044,by decide⟩) (atomRight ⟨4044,by decide⟩) := by
  have hs : atomSpan ⟨4044,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4044,by decide⟩ = (⟨1063449711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4044,by decide⟩ = (⟨448648739,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4044_0_0j0
  · exact n4044_0_0j1
  · exact n4044_0_0j2
  · exact n4044_0_0j3
  · exact n4044_0_0j4
  · exact n4044_0_0j5
  · exact n4044_0_0j6
  · exact n4044_0_0j7
  · exact n4044_0_0j8
  · exact n4044_0_0j9
  · exact n4044_0_0j10
private theorem n4045_0_0j0 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t0
private theorem n4045_0_0j1 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t1
private theorem n4045_0_0j2 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t2
private theorem n4045_0_0j3 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t3
private theorem n4045_0_0j5 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t5
private theorem n4045_0_0j6 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4045_0_0v (fun _ => activeSpan126) n4045_0_0t6
private theorem n4045_0_0j7 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t7
private theorem n4045_0_0j8 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t8
private theorem n4045_0_0j9 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4045_0_0v (by simp) n4045_0_0t9
private theorem n4045_0_0j4 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4045_valid endpointValue4046_valid endpointPass4045_4
private theorem n4045_0_0j10 : SpanFeatureComponent (atomOwner ⟨4045,by decide⟩) 126 (⟨448648739,707788800,by decide,by decide⟩ : ℚ) (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4045_valid endpointValue4046_valid endpointPass4045_10
theorem atomReplay4045 : Numerics.SpanFeatureBounds (atomOwner ⟨4045,by decide⟩) (atomSpan ⟨4045,by decide⟩) (atomLeft ⟨4045,by decide⟩) (atomRight ⟨4045,by decide⟩) := by
  have hs : atomSpan ⟨4045,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4045,by decide⟩ = (⟨448648739,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4045,by decide⟩ = (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4045_0_0j0
  · exact n4045_0_0j1
  · exact n4045_0_0j2
  · exact n4045_0_0j3
  · exact n4045_0_0j4
  · exact n4045_0_0j5
  · exact n4045_0_0j6
  · exact n4045_0_0j7
  · exact n4045_0_0j8
  · exact n4045_0_0j9
  · exact n4045_0_0j10
private theorem n4046_0_0j0 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t0
private theorem n4046_0_0j1 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t1
private theorem n4046_0_0j2 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t2
private theorem n4046_0_0j3 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t3
private theorem n4046_0_0j5 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t5
private theorem n4046_0_0j6 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4046_0_0v (fun _ => activeSpan126) n4046_0_0t6
private theorem n4046_0_0j7 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t7
private theorem n4046_0_0j8 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t8
private theorem n4046_0_0j9 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4046_0_0v (by simp) n4046_0_0t9
private theorem n4046_0_0j4 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4046_valid endpointValue4047_valid endpointPass4046_4
private theorem n4046_0_0j10 : SpanFeatureComponent (atomOwner ⟨4046,by decide⟩) 126 (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) (⟨132936439,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4046_valid endpointValue4047_valid endpointPass4046_10
theorem atomReplay4046 : Numerics.SpanFeatureBounds (atomOwner ⟨4046,by decide⟩) (atomSpan ⟨4046,by decide⟩) (atomLeft ⟨4046,by decide⟩) (atomRight ⟨4046,by decide⟩) := by
  have hs : atomSpan ⟨4046,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4046,by decide⟩ = (⟨28713895507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4046,by decide⟩ = (⟨132936439,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4046_0_0j0
  · exact n4046_0_0j1
  · exact n4046_0_0j2
  · exact n4046_0_0j3
  · exact n4046_0_0j4
  · exact n4046_0_0j5
  · exact n4046_0_0j6
  · exact n4046_0_0j7
  · exact n4046_0_0j8
  · exact n4046_0_0j9
  · exact n4046_0_0j10
private theorem n4047_0_0j0 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t0
private theorem n4047_0_0j1 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t1
private theorem n4047_0_0j2 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t2
private theorem n4047_0_0j3 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t3
private theorem n4047_0_0j5 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t5
private theorem n4047_0_0j6 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4047_0_0v (fun _ => activeSpan126) n4047_0_0t6
private theorem n4047_0_0j7 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t7
private theorem n4047_0_0j8 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t8
private theorem n4047_0_0j9 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4047_0_0v (by simp) n4047_0_0t9
private theorem n4047_0_0j4 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4047_valid endpointValue4048_valid endpointPass4047_4
private theorem n4047_0_0j10 : SpanFeatureComponent (atomOwner ⟨4047,by decide⟩) 126 (⟨132936439,209715200,by decide,by decide⟩ : ℚ) (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4047_valid endpointValue4048_valid endpointPass4047_10
theorem atomReplay4047 : Numerics.SpanFeatureBounds (atomOwner ⟨4047,by decide⟩) (atomSpan ⟨4047,by decide⟩) (atomLeft ⟨4047,by decide⟩) (atomRight ⟨4047,by decide⟩) := by
  have hs : atomSpan ⟨4047,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4047,by decide⟩ = (⟨132936439,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4047,by decide⟩ = (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4047_0_0j0
  · exact n4047_0_0j1
  · exact n4047_0_0j2
  · exact n4047_0_0j3
  · exact n4047_0_0j4
  · exact n4047_0_0j5
  · exact n4047_0_0j6
  · exact n4047_0_0j7
  · exact n4047_0_0j8
  · exact n4047_0_0j9
  · exact n4047_0_0j10
private theorem n4048_0_0j0 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t0
private theorem n4048_0_0j1 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t1
private theorem n4048_0_0j2 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t2
private theorem n4048_0_0j3 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t3
private theorem n4048_0_0j5 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t5
private theorem n4048_0_0j6 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4048_0_0v (fun _ => activeSpan126) n4048_0_0t6
private theorem n4048_0_0j7 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t7
private theorem n4048_0_0j8 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t8
private theorem n4048_0_0j9 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4048_0_0v (by simp) n4048_0_0t9
private theorem n4048_0_0j4 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4048_valid endpointValue4049_valid endpointPass4048_4
private theorem n4048_0_0j10 : SpanFeatureComponent (atomOwner ⟨4048,by decide⟩) 126 (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) (⟨56084021,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4048_valid endpointValue4049_valid endpointPass4048_10
theorem atomReplay4048 : Numerics.SpanFeatureBounds (atomOwner ⟨4048,by decide⟩) (atomSpan ⟨4048,by decide⟩) (atomLeft ⟨4048,by decide⟩) (atomRight ⟨4048,by decide⟩) := by
  have hs : atomSpan ⟨4048,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4048,by decide⟩ = (⟨28714645241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4048,by decide⟩ = (⟨56084021,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4048_0_0j0
  · exact n4048_0_0j1
  · exact n4048_0_0j2
  · exact n4048_0_0j3
  · exact n4048_0_0j4
  · exact n4048_0_0j5
  · exact n4048_0_0j6
  · exact n4048_0_0j7
  · exact n4048_0_0j8
  · exact n4048_0_0j9
  · exact n4048_0_0j10
private theorem n4049_0_0j0 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t0
private theorem n4049_0_0j1 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t1
private theorem n4049_0_0j2 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t2
private theorem n4049_0_0j3 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t3
private theorem n4049_0_0j5 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t5
private theorem n4049_0_0j6 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4049_0_0v (fun _ => activeSpan126) n4049_0_0t6
private theorem n4049_0_0j7 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t7
private theorem n4049_0_0j8 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t8
private theorem n4049_0_0j9 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4049_0_0v (by simp) n4049_0_0t9
private theorem n4049_0_0j4 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4049_valid endpointValue4050_valid endpointPass4049_4
private theorem n4049_0_0j10 : SpanFeatureComponent (atomOwner ⟨4049,by decide⟩) 126 (⟨56084021,88473600,by decide,by decide⟩ : ℚ) (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4049_valid endpointValue4050_valid endpointPass4049_10
theorem atomReplay4049 : Numerics.SpanFeatureBounds (atomOwner ⟨4049,by decide⟩) (atomSpan ⟨4049,by decide⟩) (atomLeft ⟨4049,by decide⟩) (atomRight ⟨4049,by decide⟩) := by
  have hs : atomSpan ⟨4049,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4049,by decide⟩ = (⟨56084021,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4049,by decide⟩ = (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4049_0_0j0
  · exact n4049_0_0j1
  · exact n4049_0_0j2
  · exact n4049_0_0j3
  · exact n4049_0_0j4
  · exact n4049_0_0j5
  · exact n4049_0_0j6
  · exact n4049_0_0j7
  · exact n4049_0_0j8
  · exact n4049_0_0j9
  · exact n4049_0_0j10
private theorem n4050_0_0j0 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t0
private theorem n4050_0_0j1 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t1
private theorem n4050_0_0j2 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t2
private theorem n4050_0_0j3 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t3
private theorem n4050_0_0j5 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t5
private theorem n4050_0_0j6 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4050_0_0v (fun _ => activeSpan126) n4050_0_0t6
private theorem n4050_0_0j7 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t7
private theorem n4050_0_0j8 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t8
private theorem n4050_0_0j9 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4050_0_0v (by simp) n4050_0_0t9
private theorem n4050_0_0j4 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4050_valid endpointValue4051_valid endpointPass4050_4
private theorem n4050_0_0j10 : SpanFeatureComponent (atomOwner ⟨4050,by decide⟩) 126 (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4050_valid endpointValue4051_valid endpointPass4050_10
theorem atomReplay4050 : Numerics.SpanFeatureBounds (atomOwner ⟨4050,by decide⟩) (atomSpan ⟨4050,by decide⟩) (atomLeft ⟨4050,by decide⟩) (atomRight ⟨4050,by decide⟩) := by
  have hs : atomSpan ⟨4050,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4050,by decide⟩ = (⟨1063533013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4050,by decide⟩ = (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4050_0_0j0
  · exact n4050_0_0j1
  · exact n4050_0_0j2
  · exact n4050_0_0j3
  · exact n4050_0_0j4
  · exact n4050_0_0j5
  · exact n4050_0_0j6
  · exact n4050_0_0j7
  · exact n4050_0_0j8
  · exact n4050_0_0j9
  · exact n4050_0_0j10
private theorem n4051_0_0j0 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t0
private theorem n4051_0_0j1 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t1
private theorem n4051_0_0j2 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t2
private theorem n4051_0_0j3 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t3
private theorem n4051_0_0j5 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t5
private theorem n4051_0_0j6 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4051_0_0v (fun _ => activeSpan126) n4051_0_0t6
private theorem n4051_0_0j7 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t7
private theorem n4051_0_0j8 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t8
private theorem n4051_0_0j9 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4051_0_0v (by simp) n4051_0_0t9
private theorem n4051_0_0j4 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4051_valid endpointValue4052_valid endpointPass4051_4
private theorem n4051_0_0j10 : SpanFeatureComponent (atomOwner ⟨4051,by decide⟩) 126 (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4051_valid endpointValue4052_valid endpointPass4051_10
theorem atomReplay4051 : Numerics.SpanFeatureBounds (atomOwner ⟨4051,by decide⟩) (atomSpan ⟨4051,by decide⟩) (atomLeft ⟨4051,by decide⟩) (atomRight ⟨4051,by decide⟩) := by
  have hs : atomSpan ⟨4051,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4051,by decide⟩ = (⟨3589470379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4051,by decide⟩ = (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4051_0_0j0
  · exact n4051_0_0j1
  · exact n4051_0_0j2
  · exact n4051_0_0j3
  · exact n4051_0_0j4
  · exact n4051_0_0j5
  · exact n4051_0_0j6
  · exact n4051_0_0j7
  · exact n4051_0_0j8
  · exact n4051_0_0j9
  · exact n4051_0_0j10
private theorem n4052_0_0j0 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t0
private theorem n4052_0_0j1 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t1
private theorem n4052_0_0j2 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t2
private theorem n4052_0_0j3 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t3
private theorem n4052_0_0j5 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t5
private theorem n4052_0_0j6 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4052_0_0v (fun _ => activeSpan126) n4052_0_0t6
private theorem n4052_0_0j7 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t7
private theorem n4052_0_0j8 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t8
private theorem n4052_0_0j9 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4052_0_0v (by simp) n4052_0_0t9
private theorem n4052_0_0j4 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4052_valid endpointValue4053_valid endpointPass4052_4
private theorem n4052_0_0j10 : SpanFeatureComponent (atomOwner ⟨4052,by decide⟩) 126 (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) (⟨16618347,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4052_valid endpointValue4053_valid endpointPass4052_10
theorem atomReplay4052 : Numerics.SpanFeatureBounds (atomOwner ⟨4052,by decide⟩) (atomSpan ⟨4052,by decide⟩) (atomLeft ⟨4052,by decide⟩) (atomRight ⟨4052,by decide⟩) := by
  have hs : atomSpan ⟨4052,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4052,by decide⟩ = (⟨28716133789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4052,by decide⟩ = (⟨16618347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4052_0_0j0
  · exact n4052_0_0j1
  · exact n4052_0_0j2
  · exact n4052_0_0j3
  · exact n4052_0_0j4
  · exact n4052_0_0j5
  · exact n4052_0_0j6
  · exact n4052_0_0j7
  · exact n4052_0_0j8
  · exact n4052_0_0j9
  · exact n4052_0_0j10
private theorem n4053_0_0j0 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t0
private theorem n4053_0_0j1 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t1
private theorem n4053_0_0j2 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t2
private theorem n4053_0_0j3 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t3
private theorem n4053_0_0j5 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t5
private theorem n4053_0_0j6 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4053_0_0v (fun _ => activeSpan126) n4053_0_0t6
private theorem n4053_0_0j7 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t7
private theorem n4053_0_0j8 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t8
private theorem n4053_0_0j9 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4053_0_0v (by simp) n4053_0_0t9
private theorem n4053_0_0j4 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4053_valid endpointValue4054_valid endpointPass4053_4
private theorem n4053_0_0j10 : SpanFeatureComponent (atomOwner ⟨4053,by decide⟩) 126 (⟨16618347,26214400,by decide,by decide⟩ : ℚ) (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4053_valid endpointValue4054_valid endpointPass4053_10
theorem atomReplay4053 : Numerics.SpanFeatureBounds (atomOwner ⟨4053,by decide⟩) (atomSpan ⟨4053,by decide⟩) (atomLeft ⟨4053,by decide⟩) (atomRight ⟨4053,by decide⟩) := by
  have hs : atomSpan ⟨4053,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4053,by decide⟩ = (⟨16618347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4053,by decide⟩ = (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4053_0_0j0
  · exact n4053_0_0j1
  · exact n4053_0_0j2
  · exact n4053_0_0j3
  · exact n4053_0_0j4
  · exact n4053_0_0j5
  · exact n4053_0_0j6
  · exact n4053_0_0j7
  · exact n4053_0_0j8
  · exact n4053_0_0j9
  · exact n4053_0_0j10
private theorem n4054_0_0j0 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t0
private theorem n4054_0_0j1 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t1
private theorem n4054_0_0j2 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t2
private theorem n4054_0_0j3 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t3
private theorem n4054_0_0j5 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t5
private theorem n4054_0_0j6 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4054_0_0v (fun _ => activeSpan126) n4054_0_0t6
private theorem n4054_0_0j7 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t7
private theorem n4054_0_0j8 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t8
private theorem n4054_0_0j9 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4054_0_0v (by simp) n4054_0_0t9
private theorem n4054_0_0j4 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4054_valid endpointValue4055_valid endpointPass4054_4
private theorem n4054_0_0j10 : SpanFeatureComponent (atomOwner ⟨4054,by decide⟩) 126 (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4054_valid endpointValue4055_valid endpointPass4054_10
theorem atomReplay4054 : Numerics.SpanFeatureBounds (atomOwner ⟨4054,by decide⟩) (atomSpan ⟨4054,by decide⟩) (atomLeft ⟨4054,by decide⟩) (atomRight ⟨4054,by decide⟩) := by
  have hs : atomSpan ⟨4054,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4054,by decide⟩ = (⟨28716872507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4054,by decide⟩ = (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4054_0_0j0
  · exact n4054_0_0j1
  · exact n4054_0_0j2
  · exact n4054_0_0j3
  · exact n4054_0_0j4
  · exact n4054_0_0j5
  · exact n4054_0_0j6
  · exact n4054_0_0j7
  · exact n4054_0_0j8
  · exact n4054_0_0j9
  · exact n4054_0_0j10
private theorem n4055_0_0j0 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t0
private theorem n4055_0_0j1 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t1
private theorem n4055_0_0j2 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t2
private theorem n4055_0_0j3 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t3
private theorem n4055_0_0j5 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t5
private theorem n4055_0_0j6 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4055_0_0v (fun _ => activeSpan126) n4055_0_0t6
private theorem n4055_0_0j7 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t7
private theorem n4055_0_0j8 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t8
private theorem n4055_0_0j9 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4055_0_0v (by simp) n4055_0_0t9
private theorem n4055_0_0j4 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4055_valid endpointValue4056_valid endpointPass4055_4
private theorem n4055_0_0j10 : SpanFeatureComponent (atomOwner ⟨4055,by decide⟩) 126 (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4055_valid endpointValue4056_valid endpointPass4055_10
theorem atomReplay4055 : Numerics.SpanFeatureBounds (atomOwner ⟨4055,by decide⟩) (atomSpan ⟨4055,by decide⟩) (atomLeft ⟨4055,by decide⟩) (atomRight ⟨4055,by decide⟩) := by
  have hs : atomSpan ⟨4055,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4055,by decide⟩ = (⟨3589655057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4055,by decide⟩ = (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4055_0_0j0
  · exact n4055_0_0j1
  · exact n4055_0_0j2
  · exact n4055_0_0j3
  · exact n4055_0_0j4
  · exact n4055_0_0j5
  · exact n4055_0_0j6
  · exact n4055_0_0j7
  · exact n4055_0_0j8
  · exact n4055_0_0j9
  · exact n4055_0_0j10
private theorem n4056_0_0j0 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t0
private theorem n4056_0_0j1 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t1
private theorem n4056_0_0j2 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t2
private theorem n4056_0_0j3 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t3
private theorem n4056_0_0j5 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t5
private theorem n4056_0_0j6 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4056_0_0v (fun _ => activeSpan126) n4056_0_0t6
private theorem n4056_0_0j7 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t7
private theorem n4056_0_0j8 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t8
private theorem n4056_0_0j9 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4056_0_0v (by simp) n4056_0_0t9
private theorem n4056_0_0j4 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4056_valid endpointValue4057_valid endpointPass4056_4
private theorem n4056_0_0j10 : SpanFeatureComponent (atomOwner ⟨4056,by decide⟩) 126 (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) (⟨876403,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4056_valid endpointValue4057_valid endpointPass4056_10
theorem atomReplay4056 : Numerics.SpanFeatureBounds (atomOwner ⟨4056,by decide⟩) (atomSpan ⟨4056,by decide⟩) (atomLeft ⟨4056,by decide⟩) (atomRight ⟨4056,by decide⟩) := by
  have hs : atomSpan ⟨4056,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4056,by decide⟩ = (⟨1063615091,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4056,by decide⟩ = (⟨876403,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4056_0_0j0
  · exact n4056_0_0j1
  · exact n4056_0_0j2
  · exact n4056_0_0j3
  · exact n4056_0_0j4
  · exact n4056_0_0j5
  · exact n4056_0_0j6
  · exact n4056_0_0j7
  · exact n4056_0_0j8
  · exact n4056_0_0j9
  · exact n4056_0_0j10
private theorem n4057_0_0j0 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t0
private theorem n4057_0_0j1 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t1
private theorem n4057_0_0j2 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t2
private theorem n4057_0_0j3 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t3
private theorem n4057_0_0j5 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t5
private theorem n4057_0_0j6 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4057_0_0v (fun _ => activeSpan126) n4057_0_0t6
private theorem n4057_0_0j7 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t7
private theorem n4057_0_0j8 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t8
private theorem n4057_0_0j9 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4057_0_0v (by simp) n4057_0_0t9
private theorem n4057_0_0j4 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4057_valid endpointValue4058_valid endpointPass4057_4
private theorem n4057_0_0j10 : SpanFeatureComponent (atomOwner ⟨4057,by decide⟩) 126 (⟨876403,1382400,by decide,by decide⟩ : ℚ) (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4057_valid endpointValue4058_valid endpointPass4057_10
theorem atomReplay4057 : Numerics.SpanFeatureBounds (atomOwner ⟨4057,by decide⟩) (atomSpan ⟨4057,by decide⟩) (atomLeft ⟨4057,by decide⟩) (atomRight ⟨4057,by decide⟩) := by
  have hs : atomSpan ⟨4057,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4057,by decide⟩ = (⟨876403,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4057,by decide⟩ = (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4057_0_0j0
  · exact n4057_0_0j1
  · exact n4057_0_0j2
  · exact n4057_0_0j3
  · exact n4057_0_0j4
  · exact n4057_0_0j5
  · exact n4057_0_0j6
  · exact n4057_0_0j7
  · exact n4057_0_0j8
  · exact n4057_0_0j9
  · exact n4057_0_0j10
private theorem n4058_0_0j0 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t0
private theorem n4058_0_0j1 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t1
private theorem n4058_0_0j2 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t2
private theorem n4058_0_0j3 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t3
private theorem n4058_0_0j5 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t5
private theorem n4058_0_0j6 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4058_0_0v (fun _ => activeSpan126) n4058_0_0t6
private theorem n4058_0_0j7 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t7
private theorem n4058_0_0j8 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t8
private theorem n4058_0_0j9 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4058_0_0v (by simp) n4058_0_0t9
private theorem n4058_0_0j4 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4058_valid endpointValue4059_valid endpointPass4058_4
private theorem n4058_0_0j10 : SpanFeatureComponent (atomOwner ⟨4058,by decide⟩) 126 (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) (⟨132956957,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4058_valid endpointValue4059_valid endpointPass4058_10
theorem atomReplay4058 : Numerics.SpanFeatureBounds (atomOwner ⟨4058,by decide⟩) (atomSpan ⟨4058,by decide⟩) (atomLeft ⟨4058,by decide⟩) (atomRight ⟨4058,by decide⟩) := by
  have hs : atomSpan ⟨4058,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4058,by decide⟩ = (⟨28718338591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4058,by decide⟩ = (⟨132956957,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4058_0_0j0
  · exact n4058_0_0j1
  · exact n4058_0_0j2
  · exact n4058_0_0j3
  · exact n4058_0_0j4
  · exact n4058_0_0j5
  · exact n4058_0_0j6
  · exact n4058_0_0j7
  · exact n4058_0_0j8
  · exact n4058_0_0j9
  · exact n4058_0_0j10
private theorem n4059_0_0j0 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t0
private theorem n4059_0_0j1 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t1
private theorem n4059_0_0j2 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t2
private theorem n4059_0_0j3 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t3
private theorem n4059_0_0j5 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t5
private theorem n4059_0_0j6 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4059_0_0v (fun _ => activeSpan126) n4059_0_0t6
private theorem n4059_0_0j7 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t7
private theorem n4059_0_0j8 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t8
private theorem n4059_0_0j9 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4059_0_0v (by simp) n4059_0_0t9
private theorem n4059_0_0j4 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4059_valid endpointValue4060_valid endpointPass4059_4
private theorem n4059_0_0j10 : SpanFeatureComponent (atomOwner ⟨4059,by decide⟩) 126 (⟨132956957,209715200,by decide,by decide⟩ : ℚ) (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4059_valid endpointValue4060_valid endpointPass4059_10
theorem atomReplay4059 : Numerics.SpanFeatureBounds (atomOwner ⟨4059,by decide⟩) (atomSpan ⟨4059,by decide⟩) (atomLeft ⟨4059,by decide⟩) (atomRight ⟨4059,by decide⟩) := by
  have hs : atomSpan ⟨4059,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4059,by decide⟩ = (⟨132956957,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4059,by decide⟩ = (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4059_0_0j0
  · exact n4059_0_0j1
  · exact n4059_0_0j2
  · exact n4059_0_0j3
  · exact n4059_0_0j4
  · exact n4059_0_0j5
  · exact n4059_0_0j6
  · exact n4059_0_0j7
  · exact n4059_0_0j8
  · exact n4059_0_0j9
  · exact n4059_0_0j10
private theorem n4060_0_0j0 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t0
private theorem n4060_0_0j1 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t1
private theorem n4060_0_0j2 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t2
private theorem n4060_0_0j3 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t3
private theorem n4060_0_0j5 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t5
private theorem n4060_0_0j6 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4060_0_0v (fun _ => activeSpan126) n4060_0_0t6
private theorem n4060_0_0j7 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t7
private theorem n4060_0_0j8 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t8
private theorem n4060_0_0j9 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4060_0_0v (by simp) n4060_0_0t9
private theorem n4060_0_0j4 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4060_valid endpointValue4061_valid endpointPass4060_4
private theorem n4060_0_0j10 : SpanFeatureComponent (atomOwner ⟨4060,by decide⟩) 126 (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) (⟨448741063,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4060_valid endpointValue4061_valid endpointPass4060_10
theorem atomReplay4060 : Numerics.SpanFeatureBounds (atomOwner ⟨4060,by decide⟩) (atomSpan ⟨4060,by decide⟩) (atomLeft ⟨4060,by decide⟩) (atomRight ⟨4060,by decide⟩) := by
  have hs : atomSpan ⟨4060,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4060,by decide⟩ = (⟨28719065861,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4060,by decide⟩ = (⟨448741063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4060_0_0j0
  · exact n4060_0_0j1
  · exact n4060_0_0j2
  · exact n4060_0_0j3
  · exact n4060_0_0j4
  · exact n4060_0_0j5
  · exact n4060_0_0j6
  · exact n4060_0_0j7
  · exact n4060_0_0j8
  · exact n4060_0_0j9
  · exact n4060_0_0j10
private theorem n4061_0_0j0 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t0
private theorem n4061_0_0j1 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t1
private theorem n4061_0_0j2 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t2
private theorem n4061_0_0j3 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t3
private theorem n4061_0_0j5 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t5
private theorem n4061_0_0j6 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4061_0_0v (fun _ => activeSpan126) n4061_0_0t6
private theorem n4061_0_0j7 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t7
private theorem n4061_0_0j8 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t8
private theorem n4061_0_0j9 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4061_0_0v (by simp) n4061_0_0t9
private theorem n4061_0_0j4 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4061_valid endpointValue4062_valid endpointPass4061_4
private theorem n4061_0_0j10 : SpanFeatureComponent (atomOwner ⟨4061,by decide⟩) 126 (⟨448741063,707788800,by decide,by decide⟩ : ℚ) (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4061_valid endpointValue4062_valid endpointPass4061_10
theorem atomReplay4061 : Numerics.SpanFeatureBounds (atomOwner ⟨4061,by decide⟩) (atomSpan ⟨4061,by decide⟩) (atomLeft ⟨4061,by decide⟩) (atomRight ⟨4061,by decide⟩) := by
  have hs : atomSpan ⟨4061,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4061,by decide⟩ = (⟨448741063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4061,by decide⟩ = (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4061_0_0j0
  · exact n4061_0_0j1
  · exact n4061_0_0j2
  · exact n4061_0_0j3
  · exact n4061_0_0j4
  · exact n4061_0_0j5
  · exact n4061_0_0j6
  · exact n4061_0_0j7
  · exact n4061_0_0j8
  · exact n4061_0_0j9
  · exact n4061_0_0j10
private theorem n4062_0_0j0 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t0
private theorem n4062_0_0j1 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t1
private theorem n4062_0_0j2 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t2
private theorem n4062_0_0j3 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t3
private theorem n4062_0_0j5 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t5
private theorem n4062_0_0j6 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4062_0_0v (fun _ => activeSpan126) n4062_0_0t6
private theorem n4062_0_0j7 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t7
private theorem n4062_0_0j8 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t8
private theorem n4062_0_0j9 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4062_0_0v (by simp) n4062_0_0t9
private theorem n4062_0_0j4 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4062_valid endpointValue4063_valid endpointPass4062_4
private theorem n4062_0_0j10 : SpanFeatureComponent (atomOwner ⟨4062,by decide⟩) 126 (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4062_valid endpointValue4063_valid endpointPass4062_10
theorem atomReplay4062 : Numerics.SpanFeatureBounds (atomOwner ⟨4062,by decide⟩) (atomSpan ⟨4062,by decide⟩) (atomLeft ⟨4062,by decide⟩) (atomRight ⟨4062,by decide⟩) := by
  have hs : atomSpan ⟨4062,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4062,by decide⟩ = (⟨1063695897,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4062,by decide⟩ = (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4062_0_0j0
  · exact n4062_0_0j1
  · exact n4062_0_0j2
  · exact n4062_0_0j3
  · exact n4062_0_0j4
  · exact n4062_0_0j5
  · exact n4062_0_0j6
  · exact n4062_0_0j7
  · exact n4062_0_0j8
  · exact n4062_0_0j9
  · exact n4062_0_0j10
private theorem n4063_0_0j0 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t0
private theorem n4063_0_0j1 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t1
private theorem n4063_0_0j2 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t2
private theorem n4063_0_0j3 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t3
private theorem n4063_0_0j5 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t5
private theorem n4063_0_0j6 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4063_0_0v (fun _ => activeSpan126) n4063_0_0t6
private theorem n4063_0_0j7 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t7
private theorem n4063_0_0j8 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t8
private theorem n4063_0_0j9 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4063_0_0v (by simp) n4063_0_0t9
private theorem n4063_0_0j4 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4063_valid endpointValue4064_valid endpointPass4063_4
private theorem n4063_0_0j10 : SpanFeatureComponent (atomOwner ⟨4063,by decide⟩) 126 (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4063_valid endpointValue4064_valid endpointPass4063_10
theorem atomReplay4063 : Numerics.SpanFeatureBounds (atomOwner ⟨4063,by decide⟩) (atomSpan ⟨4063,by decide⟩) (atomLeft ⟨4063,by decide⟩) (atomRight ⟨4063,by decide⟩) := by
  have hs : atomSpan ⟨4063,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4063,by decide⟩ = (⟨3590018677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4063,by decide⟩ = (⟨28720508617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4063_0_0j0
  · exact n4063_0_0j1
  · exact n4063_0_0j2
  · exact n4063_0_0j3
  · exact n4063_0_0j4
  · exact n4063_0_0j5
  · exact n4063_0_0j6
  · exact n4063_0_0j7
  · exact n4063_0_0j8
  · exact n4063_0_0j9
  · exact n4063_0_0j10

theorem replayPart126 : CoversIndices AtomReplayed 4032 4064 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4032 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4032
  · intro h
    exact atomReplay4033
  · intro h
    exact atomReplay4034
  · intro h
    exact atomReplay4035
  · intro h
    exact atomReplay4036
  · intro h
    exact atomReplay4037
  · intro h
    exact atomReplay4038
  · intro h
    exact atomReplay4039
  · intro h
    exact atomReplay4040
  · intro h
    exact atomReplay4041
  · intro h
    exact atomReplay4042
  · intro h
    exact atomReplay4043
  · intro h
    exact atomReplay4044
  · intro h
    exact atomReplay4045
  · intro h
    exact atomReplay4046
  · intro h
    exact atomReplay4047
  · intro h
    exact atomReplay4048
  · intro h
    exact atomReplay4049
  · intro h
    exact atomReplay4050
  · intro h
    exact atomReplay4051
  · intro h
    exact atomReplay4052
  · intro h
    exact atomReplay4053
  · intro h
    exact atomReplay4054
  · intro h
    exact atomReplay4055
  · intro h
    exact atomReplay4056
  · intro h
    exact atomReplay4057
  · intro h
    exact atomReplay4058
  · intro h
    exact atomReplay4059
  · intro h
    exact atomReplay4060
  · intro h
    exact atomReplay4061
  · intro h
    exact atomReplay4062
  · intro h
    exact atomReplay4063
end Frankl.CertificateFeature
