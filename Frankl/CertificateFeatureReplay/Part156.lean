import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part156
import Frankl.CertificateFeatureReplay.Part154
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4992_0_0j0 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t0
private theorem n4992_0_0j1 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t1
private theorem n4992_0_0j2 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t2
private theorem n4992_0_0j3 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t3
private theorem n4992_0_0j5 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t5
private theorem n4992_0_0j6 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4992_0_0v (fun _ => activeSpan128) n4992_0_0t6
private theorem n4992_0_0j7 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t7
private theorem n4992_0_0j8 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t8
private theorem n4992_0_0j9 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4992_0_0v (by simp) n4992_0_0t9
private theorem n4992_0_0j4 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4992_valid endpointValue4993_valid endpointPass4992_4
private theorem n4992_0_0j10 : SpanFeatureComponent (atomOwner ⟨4992,by decide⟩) 128 (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) (⟨134372449,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4992_valid endpointValue4993_valid endpointPass4992_10
theorem atomReplay4992 : Numerics.SpanFeatureBounds (atomOwner ⟨4992,by decide⟩) (atomSpan ⟨4992,by decide⟩) (atomLeft ⟨4992,by decide⟩) (atomRight ⟨4992,by decide⟩) := by
  have hs : atomSpan ⟨4992,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4992,by decide⟩ = (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4992,by decide⟩ = (⟨134372449,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4992_0_0j0
  · exact n4992_0_0j1
  · exact n4992_0_0j2
  · exact n4992_0_0j3
  · exact n4992_0_0j4
  · exact n4992_0_0j5
  · exact n4992_0_0j6
  · exact n4992_0_0j7
  · exact n4992_0_0j8
  · exact n4992_0_0j9
  · exact n4992_0_0j10
private theorem n4993_0_0j0 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t0
private theorem n4993_0_0j1 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t1
private theorem n4993_0_0j2 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t2
private theorem n4993_0_0j3 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t3
private theorem n4993_0_0j5 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t5
private theorem n4993_0_0j6 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4993_0_0v (fun _ => activeSpan128) n4993_0_0t6
private theorem n4993_0_0j7 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t7
private theorem n4993_0_0j8 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t8
private theorem n4993_0_0j9 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4993_0_0v (by simp) n4993_0_0t9
private theorem n4993_0_0j4 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4993_valid endpointValue4994_valid endpointPass4993_4
private theorem n4993_0_0j10 : SpanFeatureComponent (atomOwner ⟨4993,by decide⟩) 128 (⟨134372449,209715200,by decide,by decide⟩ : ℚ) (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4993_valid endpointValue4994_valid endpointPass4993_10
theorem atomReplay4993 : Numerics.SpanFeatureBounds (atomOwner ⟨4993,by decide⟩) (atomSpan ⟨4993,by decide⟩) (atomLeft ⟨4993,by decide⟩) (atomRight ⟨4993,by decide⟩) := by
  have hs : atomSpan ⟨4993,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4993,by decide⟩ = (⟨134372449,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4993,by decide⟩ = (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4993_0_0j0
  · exact n4993_0_0j1
  · exact n4993_0_0j2
  · exact n4993_0_0j3
  · exact n4993_0_0j4
  · exact n4993_0_0j5
  · exact n4993_0_0j6
  · exact n4993_0_0j7
  · exact n4993_0_0j8
  · exact n4993_0_0j9
  · exact n4993_0_0j10
private theorem n4994_0_0j0 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t0
private theorem n4994_0_0j1 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t1
private theorem n4994_0_0j2 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t2
private theorem n4994_0_0j3 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t3
private theorem n4994_0_0j5 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t5
private theorem n4994_0_0j6 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4994_0_0v (fun _ => activeSpan128) n4994_0_0t6
private theorem n4994_0_0j7 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t7
private theorem n4994_0_0j8 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t8
private theorem n4994_0_0j9 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4994_0_0v (by simp) n4994_0_0t9
private theorem n4994_0_0j4 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4994_valid endpointValue4995_valid endpointPass4994_4
private theorem n4994_0_0j10 : SpanFeatureComponent (atomOwner ⟨4994,by decide⟩) 128 (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) (⟨453517201,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4994_valid endpointValue4995_valid endpointPass4994_10
theorem atomReplay4994 : Numerics.SpanFeatureBounds (atomOwner ⟨4994,by decide⟩) (atomSpan ⟨4994,by decide⟩) (atomLeft ⟨4994,by decide⟩) (atomRight ⟨4994,by decide⟩) := by
  have hs : atomSpan ⟨4994,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4994,by decide⟩ = (⟨29024774333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4994,by decide⟩ = (⟨453517201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4994_0_0j0
  · exact n4994_0_0j1
  · exact n4994_0_0j2
  · exact n4994_0_0j3
  · exact n4994_0_0j4
  · exact n4994_0_0j5
  · exact n4994_0_0j6
  · exact n4994_0_0j7
  · exact n4994_0_0j8
  · exact n4994_0_0j9
  · exact n4994_0_0j10
private theorem n4995_0_0j0 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t0
private theorem n4995_0_0j1 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t1
private theorem n4995_0_0j2 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t2
private theorem n4995_0_0j3 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t3
private theorem n4995_0_0j5 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t5
private theorem n4995_0_0j6 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4995_0_0v (fun _ => activeSpan128) n4995_0_0t6
private theorem n4995_0_0j7 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t7
private theorem n4995_0_0j8 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t8
private theorem n4995_0_0j9 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4995_0_0v (by simp) n4995_0_0t9
private theorem n4995_0_0j4 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4995_valid endpointValue4996_valid endpointPass4995_4
private theorem n4995_0_0j10 : SpanFeatureComponent (atomOwner ⟨4995,by decide⟩) 128 (⟨453517201,707788800,by decide,by decide⟩ : ℚ) (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4995_valid endpointValue4996_valid endpointPass4995_10
theorem atomReplay4995 : Numerics.SpanFeatureBounds (atomOwner ⟨4995,by decide⟩) (atomSpan ⟨4995,by decide⟩) (atomLeft ⟨4995,by decide⟩) (atomRight ⟨4995,by decide⟩) := by
  have hs : atomSpan ⟨4995,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4995,by decide⟩ = (⟨453517201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4995,by decide⟩ = (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4995_0_0j0
  · exact n4995_0_0j1
  · exact n4995_0_0j2
  · exact n4995_0_0j3
  · exact n4995_0_0j4
  · exact n4995_0_0j5
  · exact n4995_0_0j6
  · exact n4995_0_0j7
  · exact n4995_0_0j8
  · exact n4995_0_0j9
  · exact n4995_0_0j10
private theorem n4996_0_0j0 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t0
private theorem n4996_0_0j1 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t1
private theorem n4996_0_0j2 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t2
private theorem n4996_0_0j3 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t3
private theorem n4996_0_0j5 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t5
private theorem n4996_0_0j6 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4996_0_0v (fun _ => activeSpan128) n4996_0_0t6
private theorem n4996_0_0j7 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t7
private theorem n4996_0_0j8 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t8
private theorem n4996_0_0j9 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4996_0_0v (by simp) n4996_0_0t9
private theorem n4996_0_0j4 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4996_valid endpointValue4997_valid endpointPass4996_4
private theorem n4996_0_0j10 : SpanFeatureComponent (atomOwner ⟨4996,by decide⟩) 128 (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4996_valid endpointValue4997_valid endpointPass4996_10
theorem atomReplay4996 : Numerics.SpanFeatureBounds (atomOwner ⟨4996,by decide⟩) (atomSpan ⟨4996,by decide⟩) (atomLeft ⟨4996,by decide⟩) (atomRight ⟨4996,by decide⟩) := by
  have hs : atomSpan ⟨4996,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4996,by decide⟩ = (⟨1075015873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4996,by decide⟩ = (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4996_0_0j0
  · exact n4996_0_0j1
  · exact n4996_0_0j2
  · exact n4996_0_0j3
  · exact n4996_0_0j4
  · exact n4996_0_0j5
  · exact n4996_0_0j6
  · exact n4996_0_0j7
  · exact n4996_0_0j8
  · exact n4996_0_0j9
  · exact n4996_0_0j10
private theorem n4997_0_0j0 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t0
private theorem n4997_0_0j1 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t1
private theorem n4997_0_0j2 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t2
private theorem n4997_0_0j3 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t3
private theorem n4997_0_0j5 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t5
private theorem n4997_0_0j6 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4997_0_0v (fun _ => activeSpan128) n4997_0_0t6
private theorem n4997_0_0j7 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t7
private theorem n4997_0_0j8 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t8
private theorem n4997_0_0j9 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4997_0_0v (by simp) n4997_0_0t9
private theorem n4997_0_0j4 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4997_valid endpointValue4998_valid endpointPass4997_4
private theorem n4997_0_0j10 : SpanFeatureComponent (atomOwner ⟨4997,by decide⟩) 128 (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4997_valid endpointValue4998_valid endpointPass4997_10
theorem atomReplay4997 : Numerics.SpanFeatureBounds (atomOwner ⟨4997,by decide⟩) (atomSpan ⟨4997,by decide⟩) (atomLeft ⟨4997,by decide⟩) (atomRight ⟨4997,by decide⟩) := by
  have hs : atomSpan ⟨4997,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4997,by decide⟩ = (⟨3628219681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4997,by decide⟩ = (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4997_0_0j0
  · exact n4997_0_0j1
  · exact n4997_0_0j2
  · exact n4997_0_0j3
  · exact n4997_0_0j4
  · exact n4997_0_0j5
  · exact n4997_0_0j6
  · exact n4997_0_0j7
  · exact n4997_0_0j8
  · exact n4997_0_0j9
  · exact n4997_0_0j10
private theorem n4998_0_0j0 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t0
private theorem n4998_0_0j1 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t1
private theorem n4998_0_0j2 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t2
private theorem n4998_0_0j3 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t3
private theorem n4998_0_0j5 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t5
private theorem n4998_0_0j6 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4998_0_0v (fun _ => activeSpan128) n4998_0_0t6
private theorem n4998_0_0j7 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t7
private theorem n4998_0_0j8 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t8
private theorem n4998_0_0j9 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4998_0_0v (by simp) n4998_0_0t9
private theorem n4998_0_0j4 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4998_valid endpointValue4999_valid endpointPass4998_4
private theorem n4998_0_0j10 : SpanFeatureComponent (atomOwner ⟨4998,by decide⟩) 128 (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) (⟨4101,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4998_valid endpointValue4999_valid endpointPass4998_10
theorem atomReplay4998 : Numerics.SpanFeatureBounds (atomOwner ⟨4998,by decide⟩) (atomSpan ⟨4998,by decide⟩) (atomLeft ⟨4998,by decide⟩) (atomRight ⟨4998,by decide⟩) := by
  have hs : atomSpan ⟨4998,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4998,by decide⟩ = (⟨29026087489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4998,by decide⟩ = (⟨4101,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4998_0_0j0
  · exact n4998_0_0j1
  · exact n4998_0_0j2
  · exact n4998_0_0j3
  · exact n4998_0_0j4
  · exact n4998_0_0j5
  · exact n4998_0_0j6
  · exact n4998_0_0j7
  · exact n4998_0_0j8
  · exact n4998_0_0j9
  · exact n4998_0_0j10
private theorem n4999_0_0j0 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t0
private theorem n4999_0_0j1 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t1
private theorem n4999_0_0j2 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t2
private theorem n4999_0_0j3 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t3
private theorem n4999_0_0j5 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t5
private theorem n4999_0_0j6 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4999_0_0v (fun _ => activeSpan128) n4999_0_0t6
private theorem n4999_0_0j7 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t7
private theorem n4999_0_0j8 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t8
private theorem n4999_0_0j9 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4999_0_0v (by simp) n4999_0_0t9
private theorem n4999_0_0j4 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4999_valid endpointValue5000_valid endpointPass4999_4
private theorem n4999_0_0j10 : SpanFeatureComponent (atomOwner ⟨4999,by decide⟩) 128 (⟨4101,6400,by decide,by decide⟩ : ℚ) (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4999_valid endpointValue5000_valid endpointPass4999_10
theorem atomReplay4999 : Numerics.SpanFeatureBounds (atomOwner ⟨4999,by decide⟩) (atomSpan ⟨4999,by decide⟩) (atomLeft ⟨4999,by decide⟩) (atomRight ⟨4999,by decide⟩) := by
  have hs : atomSpan ⟨4999,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4999,by decide⟩ = (⟨4101,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4999,by decide⟩ = (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4999_0_0j0
  · exact n4999_0_0j1
  · exact n4999_0_0j2
  · exact n4999_0_0j3
  · exact n4999_0_0j4
  · exact n4999_0_0j5
  · exact n4999_0_0j6
  · exact n4999_0_0j7
  · exact n4999_0_0j8
  · exact n4999_0_0j9
  · exact n4999_0_0j10
private theorem n5000_0_0j0 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t0
private theorem n5000_0_0j1 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t1
private theorem n5000_0_0j2 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t2
private theorem n5000_0_0j3 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t3
private theorem n5000_0_0j5 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t5
private theorem n5000_0_0j6 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5000_0_0v (fun _ => activeSpan128) n5000_0_0t6
private theorem n5000_0_0j7 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t7
private theorem n5000_0_0j8 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t8
private theorem n5000_0_0j9 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5000_0_0v (by simp) n5000_0_0t9
private theorem n5000_0_0j4 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5000_valid endpointValue5001_valid endpointPass5000_4
private theorem n5000_0_0j10 : SpanFeatureComponent (atomOwner ⟨5000,by decide⟩) 128 (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5000_valid endpointValue5001_valid endpointPass5000_10
theorem atomReplay5000 : Numerics.SpanFeatureBounds (atomOwner ⟨5000,by decide⟩) (atomSpan ⟨5000,by decide⟩) (atomLeft ⟨5000,by decide⟩) (atomRight ⟨5000,by decide⟩) := by
  have hs : atomSpan ⟨5000,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5000,by decide⟩ = (⟨29026751039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5000,by decide⟩ = (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5000_0_0j0
  · exact n5000_0_0j1
  · exact n5000_0_0j2
  · exact n5000_0_0j3
  · exact n5000_0_0j4
  · exact n5000_0_0j5
  · exact n5000_0_0j6
  · exact n5000_0_0j7
  · exact n5000_0_0j8
  · exact n5000_0_0j9
  · exact n5000_0_0j10
private theorem n5001_0_0j0 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t0
private theorem n5001_0_0j1 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t1
private theorem n5001_0_0j2 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t2
private theorem n5001_0_0j3 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t3
private theorem n5001_0_0j5 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t5
private theorem n5001_0_0j6 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5001_0_0v (fun _ => activeSpan128) n5001_0_0t6
private theorem n5001_0_0j7 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t7
private theorem n5001_0_0j8 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t8
private theorem n5001_0_0j9 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5001_0_0v (by simp) n5001_0_0t9
private theorem n5001_0_0j4 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5001_valid endpointValue5002_valid endpointPass5001_4
private theorem n5001_0_0j10 : SpanFeatureComponent (atomOwner ⟨5001,by decide⟩) 128 (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5001_valid endpointValue5002_valid endpointPass5001_10
theorem atomReplay5001 : Numerics.SpanFeatureBounds (atomOwner ⟨5001,by decide⟩) (atomSpan ⟨5001,by decide⟩) (atomLeft ⟨5001,by decide⟩) (atomRight ⟨5001,by decide⟩) := by
  have hs : atomSpan ⟨5001,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5001,by decide⟩ = (⟨3628385567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5001,by decide⟩ = (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5001_0_0j0
  · exact n5001_0_0j1
  · exact n5001_0_0j2
  · exact n5001_0_0j3
  · exact n5001_0_0j4
  · exact n5001_0_0j5
  · exact n5001_0_0j6
  · exact n5001_0_0j7
  · exact n5001_0_0j8
  · exact n5001_0_0j9
  · exact n5001_0_0j10
private theorem n5002_0_0j0 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t0
private theorem n5002_0_0j1 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t1
private theorem n5002_0_0j2 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t2
private theorem n5002_0_0j3 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t3
private theorem n5002_0_0j5 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t5
private theorem n5002_0_0j6 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5002_0_0v (fun _ => activeSpan128) n5002_0_0t6
private theorem n5002_0_0j7 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t7
private theorem n5002_0_0j8 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t8
private theorem n5002_0_0j9 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5002_0_0v (by simp) n5002_0_0t9
private theorem n5002_0_0j4 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5002_valid endpointValue5003_valid endpointPass5002_4
private theorem n5002_0_0j10 : SpanFeatureComponent (atomOwner ⟨5002,by decide⟩) 128 (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) (⟨453558671,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5002_valid endpointValue5003_valid endpointPass5002_10
theorem atomReplay5002 : Numerics.SpanFeatureBounds (atomOwner ⟨5002,by decide⟩) (atomSpan ⟨5002,by decide⟩) (atomLeft ⟨5002,by decide⟩) (atomRight ⟨5002,by decide⟩) := by
  have hs : atomSpan ⟨5002,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5002,by decide⟩ = (⟨1075089599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5002,by decide⟩ = (⟨453558671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5002_0_0j0
  · exact n5002_0_0j1
  · exact n5002_0_0j2
  · exact n5002_0_0j3
  · exact n5002_0_0j4
  · exact n5002_0_0j5
  · exact n5002_0_0j6
  · exact n5002_0_0j7
  · exact n5002_0_0j8
  · exact n5002_0_0j9
  · exact n5002_0_0j10
private theorem n5003_0_0j0 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t0
private theorem n5003_0_0j1 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t1
private theorem n5003_0_0j2 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t2
private theorem n5003_0_0j3 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t3
private theorem n5003_0_0j5 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t5
private theorem n5003_0_0j6 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5003_0_0v (fun _ => activeSpan128) n5003_0_0t6
private theorem n5003_0_0j7 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t7
private theorem n5003_0_0j8 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t8
private theorem n5003_0_0j9 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5003_0_0v (by simp) n5003_0_0t9
private theorem n5003_0_0j4 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5003_valid endpointValue5004_valid endpointPass5003_4
private theorem n5003_0_0j10 : SpanFeatureComponent (atomOwner ⟨5003,by decide⟩) 128 (⟨453558671,707788800,by decide,by decide⟩ : ℚ) (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5003_valid endpointValue5004_valid endpointPass5003_10
theorem atomReplay5003 : Numerics.SpanFeatureBounds (atomOwner ⟨5003,by decide⟩) (atomSpan ⟨5003,by decide⟩) (atomLeft ⟨5003,by decide⟩) (atomRight ⟨5003,by decide⟩) := by
  have hs : atomSpan ⟨5003,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5003,by decide⟩ = (⟨453558671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5003,by decide⟩ = (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5003_0_0j0
  · exact n5003_0_0j1
  · exact n5003_0_0j2
  · exact n5003_0_0j3
  · exact n5003_0_0j4
  · exact n5003_0_0j5
  · exact n5003_0_0j6
  · exact n5003_0_0j7
  · exact n5003_0_0j8
  · exact n5003_0_0j9
  · exact n5003_0_0j10
private theorem n5004_0_0j0 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t0
private theorem n5004_0_0j1 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t1
private theorem n5004_0_0j2 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t2
private theorem n5004_0_0j3 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t3
private theorem n5004_0_0j5 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t5
private theorem n5004_0_0j6 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5004_0_0v (fun _ => activeSpan128) n5004_0_0t6
private theorem n5004_0_0j7 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t7
private theorem n5004_0_0j8 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t8
private theorem n5004_0_0j9 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5004_0_0v (by simp) n5004_0_0t9
private theorem n5004_0_0j4 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5004_valid endpointValue5005_valid endpointPass5004_4
private theorem n5004_0_0j10 : SpanFeatureComponent (atomOwner ⟨5004,by decide⟩) 128 (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) (⟨134390879,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5004_valid endpointValue5005_valid endpointPass5004_10
theorem atomReplay5004 : Numerics.SpanFeatureBounds (atomOwner ⟨5004,by decide⟩) (atomSpan ⟨5004,by decide⟩) (atomLeft ⟨5004,by decide⟩) (atomRight ⟨5004,by decide⟩) := by
  have hs : atomSpan ⟨5004,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5004,by decide⟩ = (⟨29028091843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5004,by decide⟩ = (⟨134390879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5004_0_0j0
  · exact n5004_0_0j1
  · exact n5004_0_0j2
  · exact n5004_0_0j3
  · exact n5004_0_0j4
  · exact n5004_0_0j5
  · exact n5004_0_0j6
  · exact n5004_0_0j7
  · exact n5004_0_0j8
  · exact n5004_0_0j9
  · exact n5004_0_0j10
private theorem n5005_0_0j0 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t0
private theorem n5005_0_0j1 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t1
private theorem n5005_0_0j2 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t2
private theorem n5005_0_0j3 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t3
private theorem n5005_0_0j5 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t5
private theorem n5005_0_0j6 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5005_0_0v (fun _ => activeSpan128) n5005_0_0t6
private theorem n5005_0_0j7 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t7
private theorem n5005_0_0j8 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t8
private theorem n5005_0_0j9 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5005_0_0v (by simp) n5005_0_0t9
private theorem n5005_0_0j4 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5005_valid endpointValue5006_valid endpointPass5005_4
private theorem n5005_0_0j10 : SpanFeatureComponent (atomOwner ⟨5005,by decide⟩) 128 (⟨134390879,209715200,by decide,by decide⟩ : ℚ) (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5005_valid endpointValue5006_valid endpointPass5005_10
theorem atomReplay5005 : Numerics.SpanFeatureBounds (atomOwner ⟨5005,by decide⟩) (atomSpan ⟨5005,by decide⟩) (atomLeft ⟨5005,by decide⟩) (atomRight ⟨5005,by decide⟩) := by
  have hs : atomSpan ⟨5005,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5005,by decide⟩ = (⟨134390879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5005,by decide⟩ = (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5005_0_0j0
  · exact n5005_0_0j1
  · exact n5005_0_0j2
  · exact n5005_0_0j3
  · exact n5005_0_0j4
  · exact n5005_0_0j5
  · exact n5005_0_0j6
  · exact n5005_0_0j7
  · exact n5005_0_0j8
  · exact n5005_0_0j9
  · exact n5005_0_0j10
private theorem n5006_0_0j0 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t0
private theorem n5006_0_0j1 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t1
private theorem n5006_0_0j2 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t2
private theorem n5006_0_0j3 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t3
private theorem n5006_0_0j5 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t5
private theorem n5006_0_0j6 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5006_0_0v (fun _ => activeSpan128) n5006_0_0t6
private theorem n5006_0_0j7 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t7
private theorem n5006_0_0j8 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t8
private theorem n5006_0_0j9 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5006_0_0v (by simp) n5006_0_0t9
private theorem n5006_0_0j4 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5006_valid endpointValue5007_valid endpointPass5006_4
private theorem n5006_0_0j10 : SpanFeatureComponent (atomOwner ⟨5006,by decide⟩) 128 (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) (⟨56697479,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5006_valid endpointValue5007_valid endpointPass5006_10
theorem atomReplay5006 : Numerics.SpanFeatureBounds (atomOwner ⟨5006,by decide⟩) (atomSpan ⟨5006,by decide⟩) (atomLeft ⟨5006,by decide⟩) (atomRight ⟨5006,by decide⟩) := by
  have hs : atomSpan ⟨5006,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5006,by decide⟩ = (⟨29028769001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5006,by decide⟩ = (⟨56697479,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5006_0_0j0
  · exact n5006_0_0j1
  · exact n5006_0_0j2
  · exact n5006_0_0j3
  · exact n5006_0_0j4
  · exact n5006_0_0j5
  · exact n5006_0_0j6
  · exact n5006_0_0j7
  · exact n5006_0_0j8
  · exact n5006_0_0j9
  · exact n5006_0_0j10
private theorem n5007_0_0j0 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t0
private theorem n5007_0_0j1 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t1
private theorem n5007_0_0j2 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t2
private theorem n5007_0_0j3 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t3
private theorem n5007_0_0j5 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t5
private theorem n5007_0_0j6 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5007_0_0v (fun _ => activeSpan128) n5007_0_0t6
private theorem n5007_0_0j7 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t7
private theorem n5007_0_0j8 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t8
private theorem n5007_0_0j9 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5007_0_0v (by simp) n5007_0_0t9
private theorem n5007_0_0j4 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5007_valid endpointValue5008_valid endpointPass5007_4
private theorem n5007_0_0j10 : SpanFeatureComponent (atomOwner ⟨5007,by decide⟩) 128 (⟨56697479,88473600,by decide,by decide⟩ : ℚ) (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5007_valid endpointValue5008_valid endpointPass5007_10
theorem atomReplay5007 : Numerics.SpanFeatureBounds (atomOwner ⟨5007,by decide⟩) (atomSpan ⟨5007,by decide⟩) (atomLeft ⟨5007,by decide⟩) (atomRight ⟨5007,by decide⟩) := by
  have hs : atomSpan ⟨5007,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5007,by decide⟩ = (⟨56697479,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5007,by decide⟩ = (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5007_0_0j0
  · exact n5007_0_0j1
  · exact n5007_0_0j2
  · exact n5007_0_0j3
  · exact n5007_0_0j4
  · exact n5007_0_0j5
  · exact n5007_0_0j6
  · exact n5007_0_0j7
  · exact n5007_0_0j8
  · exact n5007_0_0j9
  · exact n5007_0_0j10
private theorem n5008_0_0j0 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t0
private theorem n5008_0_0j1 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t1
private theorem n5008_0_0j2 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t2
private theorem n5008_0_0j3 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t3
private theorem n5008_0_0j5 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t5
private theorem n5008_0_0j6 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5008_0_0v (fun _ => activeSpan128) n5008_0_0t6
private theorem n5008_0_0j7 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t7
private theorem n5008_0_0j8 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t8
private theorem n5008_0_0j9 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5008_0_0v (by simp) n5008_0_0t9
private theorem n5008_0_0j4 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5008_valid endpointValue5009_valid endpointPass5008_4
private theorem n5008_0_0j10 : SpanFeatureComponent (atomOwner ⟨5008,by decide⟩) 128 (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5008_valid endpointValue5009_valid endpointPass5008_10
theorem atomReplay5008 : Numerics.SpanFeatureBounds (atomOwner ⟨5008,by decide⟩) (atomSpan ⟨5008,by decide⟩) (atomLeft ⟨5008,by decide⟩) (atomRight ⟨5008,by decide⟩) := by
  have hs : atomSpan ⟨5008,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5008,by decide⟩ = (⟨1075164837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5008,by decide⟩ = (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5008_0_0j0
  · exact n5008_0_0j1
  · exact n5008_0_0j2
  · exact n5008_0_0j3
  · exact n5008_0_0j4
  · exact n5008_0_0j5
  · exact n5008_0_0j6
  · exact n5008_0_0j7
  · exact n5008_0_0j8
  · exact n5008_0_0j9
  · exact n5008_0_0j10
private theorem n5009_0_0j0 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t0
private theorem n5009_0_0j1 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t1
private theorem n5009_0_0j2 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t2
private theorem n5009_0_0j3 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t3
private theorem n5009_0_0j5 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t5
private theorem n5009_0_0j6 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5009_0_0v (fun _ => activeSpan128) n5009_0_0t6
private theorem n5009_0_0j7 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t7
private theorem n5009_0_0j8 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t8
private theorem n5009_0_0j9 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5009_0_0v (by simp) n5009_0_0t9
private theorem n5009_0_0j4 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5009_valid endpointValue5010_valid endpointPass5009_4
private theorem n5009_0_0j10 : SpanFeatureComponent (atomOwner ⟨5009,by decide⟩) 128 (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5009_valid endpointValue5010_valid endpointPass5009_10
theorem atomReplay5009 : Numerics.SpanFeatureBounds (atomOwner ⟨5009,by decide⟩) (atomSpan ⟨5009,by decide⟩) (atomLeft ⟨5009,by decide⟩) (atomRight ⟨5009,by decide⟩) := by
  have hs : atomSpan ⟨5009,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5009,by decide⟩ = (⟨3628724131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5009,by decide⟩ = (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5009_0_0j0
  · exact n5009_0_0j1
  · exact n5009_0_0j2
  · exact n5009_0_0j3
  · exact n5009_0_0j4
  · exact n5009_0_0j5
  · exact n5009_0_0j6
  · exact n5009_0_0j7
  · exact n5009_0_0j8
  · exact n5009_0_0j9
  · exact n5009_0_0j10
private theorem n5010_0_0j0 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t0
private theorem n5010_0_0j1 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t1
private theorem n5010_0_0j2 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t2
private theorem n5010_0_0j3 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t3
private theorem n5010_0_0j5 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t5
private theorem n5010_0_0j6 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5010_0_0v (fun _ => activeSpan128) n5010_0_0t6
private theorem n5010_0_0j7 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t7
private theorem n5010_0_0j8 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t8
private theorem n5010_0_0j9 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5010_0_0v (by simp) n5010_0_0t9
private theorem n5010_0_0j4 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5010_valid endpointValue5011_valid endpointPass5010_4
private theorem n5010_0_0j10 : SpanFeatureComponent (atomOwner ⟨5010,by decide⟩) 128 (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) (⟨16800047,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5010_valid endpointValue5011_valid endpointPass5010_10
theorem atomReplay5010 : Numerics.SpanFeatureBounds (atomOwner ⟨5010,by decide⟩) (atomSpan ⟨5010,by decide⟩) (atomLeft ⟨5010,by decide⟩) (atomRight ⟨5010,by decide⟩) := by
  have hs : atomSpan ⟨5010,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5010,by decide⟩ = (⟨29030136589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5010,by decide⟩ = (⟨16800047,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5010_0_0j0
  · exact n5010_0_0j1
  · exact n5010_0_0j2
  · exact n5010_0_0j3
  · exact n5010_0_0j4
  · exact n5010_0_0j5
  · exact n5010_0_0j6
  · exact n5010_0_0j7
  · exact n5010_0_0j8
  · exact n5010_0_0j9
  · exact n5010_0_0j10
private theorem n5011_0_0j0 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t0
private theorem n5011_0_0j1 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t1
private theorem n5011_0_0j2 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t2
private theorem n5011_0_0j3 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t3
private theorem n5011_0_0j5 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t5
private theorem n5011_0_0j6 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5011_0_0v (fun _ => activeSpan128) n5011_0_0t6
private theorem n5011_0_0j7 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t7
private theorem n5011_0_0j8 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t8
private theorem n5011_0_0j9 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5011_0_0v (by simp) n5011_0_0t9
private theorem n5011_0_0j4 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5011_valid endpointValue5012_valid endpointPass5011_4
private theorem n5011_0_0j10 : SpanFeatureComponent (atomOwner ⟨5011,by decide⟩) 128 (⟨16800047,26214400,by decide,by decide⟩ : ℚ) (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5011_valid endpointValue5012_valid endpointPass5011_10
theorem atomReplay5011 : Numerics.SpanFeatureBounds (atomOwner ⟨5011,by decide⟩) (atomSpan ⟨5011,by decide⟩) (atomLeft ⟨5011,by decide⟩) (atomRight ⟨5011,by decide⟩) := by
  have hs : atomSpan ⟨5011,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5011,by decide⟩ = (⟨16800047,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5011,by decide⟩ = (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5011_0_0j0
  · exact n5011_0_0j1
  · exact n5011_0_0j2
  · exact n5011_0_0j3
  · exact n5011_0_0j4
  · exact n5011_0_0j5
  · exact n5011_0_0j6
  · exact n5011_0_0j7
  · exact n5011_0_0j8
  · exact n5011_0_0j9
  · exact n5011_0_0j10
private theorem n5012_0_0j0 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t0
private theorem n5012_0_0j1 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t1
private theorem n5012_0_0j2 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t2
private theorem n5012_0_0j3 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t3
private theorem n5012_0_0j5 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t5
private theorem n5012_0_0j6 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5012_0_0v (fun _ => activeSpan128) n5012_0_0t6
private theorem n5012_0_0j7 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t7
private theorem n5012_0_0j8 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t8
private theorem n5012_0_0j9 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5012_0_0v (by simp) n5012_0_0t9
private theorem n5012_0_0j4 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5012_valid endpointValue5013_valid endpointPass5012_4
private theorem n5012_0_0j10 : SpanFeatureComponent (atomOwner ⟨5012,by decide⟩) 128 (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5012_valid endpointValue5013_valid endpointPass5012_10
theorem atomReplay5012 : Numerics.SpanFeatureBounds (atomOwner ⟨5012,by decide⟩) (atomSpan ⟨5012,by decide⟩) (atomLeft ⟨5012,by decide⟩) (atomRight ⟨5012,by decide⟩) := by
  have hs : atomSpan ⟨5012,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5012,by decide⟩ = (⟨29030826923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5012,by decide⟩ = (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5012_0_0j0
  · exact n5012_0_0j1
  · exact n5012_0_0j2
  · exact n5012_0_0j3
  · exact n5012_0_0j4
  · exact n5012_0_0j5
  · exact n5012_0_0j6
  · exact n5012_0_0j7
  · exact n5012_0_0j8
  · exact n5012_0_0j9
  · exact n5012_0_0j10
private theorem n5013_0_0j0 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t0
private theorem n5013_0_0j1 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t1
private theorem n5013_0_0j2 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t2
private theorem n5013_0_0j3 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t3
private theorem n5013_0_0j5 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t5
private theorem n5013_0_0j6 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5013_0_0v (fun _ => activeSpan128) n5013_0_0t6
private theorem n5013_0_0j7 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t7
private theorem n5013_0_0j8 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t8
private theorem n5013_0_0j9 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5013_0_0v (by simp) n5013_0_0t9
private theorem n5013_0_0j4 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5013_valid endpointValue5014_valid endpointPass5013_4
private theorem n5013_0_0j10 : SpanFeatureComponent (atomOwner ⟨5013,by decide⟩) 128 (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5013_valid endpointValue5014_valid endpointPass5013_10
theorem atomReplay5013 : Numerics.SpanFeatureBounds (atomOwner ⟨5013,by decide⟩) (atomSpan ⟨5013,by decide⟩) (atomLeft ⟨5013,by decide⟩) (atomRight ⟨5013,by decide⟩) := by
  have hs : atomSpan ⟨5013,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5013,by decide⟩ = (⟨3628896713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5013,by decide⟩ = (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5013_0_0j0
  · exact n5013_0_0j1
  · exact n5013_0_0j2
  · exact n5013_0_0j3
  · exact n5013_0_0j4
  · exact n5013_0_0j5
  · exact n5013_0_0j6
  · exact n5013_0_0j7
  · exact n5013_0_0j8
  · exact n5013_0_0j9
  · exact n5013_0_0j10
private theorem n5014_0_0j0 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t0
private theorem n5014_0_0j1 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t1
private theorem n5014_0_0j2 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t2
private theorem n5014_0_0j3 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t3
private theorem n5014_0_0j5 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t5
private theorem n5014_0_0j6 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5014_0_0v (fun _ => activeSpan128) n5014_0_0t6
private theorem n5014_0_0j7 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t7
private theorem n5014_0_0j8 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t8
private theorem n5014_0_0j9 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5014_0_0v (by simp) n5014_0_0t9
private theorem n5014_0_0j4 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5014_valid endpointValue5015_valid endpointPass5014_4
private theorem n5014_0_0j10 : SpanFeatureComponent (atomOwner ⟨5014,by decide⟩) 128 (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) (⟨7087859,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5014_valid endpointValue5015_valid endpointPass5014_10
theorem atomReplay5014 : Numerics.SpanFeatureBounds (atomOwner ⟨5014,by decide⟩) (atomSpan ⟨5014,by decide⟩) (atomLeft ⟨5014,by decide⟩) (atomRight ⟨5014,by decide⟩) := by
  have hs : atomSpan ⟨5014,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5014,by decide⟩ = (⟨1075241539,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5014,by decide⟩ = (⟨7087859,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5014_0_0j0
  · exact n5014_0_0j1
  · exact n5014_0_0j2
  · exact n5014_0_0j3
  · exact n5014_0_0j4
  · exact n5014_0_0j5
  · exact n5014_0_0j6
  · exact n5014_0_0j7
  · exact n5014_0_0j8
  · exact n5014_0_0j9
  · exact n5014_0_0j10
private theorem n5015_0_0j0 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t0
private theorem n5015_0_0j1 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t1
private theorem n5015_0_0j2 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t2
private theorem n5015_0_0j3 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t3
private theorem n5015_0_0j5 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t5
private theorem n5015_0_0j6 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5015_0_0v (fun _ => activeSpan128) n5015_0_0t6
private theorem n5015_0_0j7 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t7
private theorem n5015_0_0j8 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t8
private theorem n5015_0_0j9 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5015_0_0v (by simp) n5015_0_0t9
private theorem n5015_0_0j4 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5015_valid endpointValue5016_valid endpointPass5015_4
private theorem n5015_0_0j10 : SpanFeatureComponent (atomOwner ⟨5015,by decide⟩) 128 (⟨7087859,11059200,by decide,by decide⟩ : ℚ) (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5015_valid endpointValue5016_valid endpointPass5015_10
theorem atomReplay5015 : Numerics.SpanFeatureBounds (atomOwner ⟨5015,by decide⟩) (atomSpan ⟨5015,by decide⟩) (atomLeft ⟨5015,by decide⟩) (atomRight ⟨5015,by decide⟩) := by
  have hs : atomSpan ⟨5015,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5015,by decide⟩ = (⟨7087859,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5015,by decide⟩ = (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5015_0_0j0
  · exact n5015_0_0j1
  · exact n5015_0_0j2
  · exact n5015_0_0j3
  · exact n5015_0_0j4
  · exact n5015_0_0j5
  · exact n5015_0_0j6
  · exact n5015_0_0j7
  · exact n5015_0_0j8
  · exact n5015_0_0j9
  · exact n5015_0_0j10
private theorem n5016_0_0j0 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t0
private theorem n5016_0_0j1 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t1
private theorem n5016_0_0j2 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t2
private theorem n5016_0_0j3 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t3
private theorem n5016_0_0j5 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t5
private theorem n5016_0_0j6 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5016_0_0v (fun _ => activeSpan128) n5016_0_0t6
private theorem n5016_0_0j7 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t7
private theorem n5016_0_0j8 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t8
private theorem n5016_0_0j9 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5016_0_0v (by simp) n5016_0_0t9
private theorem n5016_0_0j4 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5016_valid endpointValue5017_valid endpointPass5016_4
private theorem n5016_0_0j10 : SpanFeatureComponent (atomOwner ⟨5016,by decide⟩) 128 (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) (⟨134410053,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5016_valid endpointValue5017_valid endpointPass5016_10
theorem atomReplay5016 : Numerics.SpanFeatureBounds (atomOwner ⟨5016,by decide⟩) (atomSpan ⟨5016,by decide⟩) (atomLeft ⟨5016,by decide⟩) (atomRight ⟨5016,by decide⟩) := by
  have hs : atomSpan ⟨5016,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5016,by decide⟩ = (⟨29032220431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5016,by decide⟩ = (⟨134410053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5016_0_0j0
  · exact n5016_0_0j1
  · exact n5016_0_0j2
  · exact n5016_0_0j3
  · exact n5016_0_0j4
  · exact n5016_0_0j5
  · exact n5016_0_0j6
  · exact n5016_0_0j7
  · exact n5016_0_0j8
  · exact n5016_0_0j9
  · exact n5016_0_0j10
private theorem n5017_0_0j0 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t0
private theorem n5017_0_0j1 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t1
private theorem n5017_0_0j2 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t2
private theorem n5017_0_0j3 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t3
private theorem n5017_0_0j5 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t5
private theorem n5017_0_0j6 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5017_0_0v (fun _ => activeSpan128) n5017_0_0t6
private theorem n5017_0_0j7 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t7
private theorem n5017_0_0j8 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t8
private theorem n5017_0_0j9 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5017_0_0v (by simp) n5017_0_0t9
private theorem n5017_0_0j4 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5017_valid endpointValue5018_valid endpointPass5017_4
private theorem n5017_0_0j10 : SpanFeatureComponent (atomOwner ⟨5017,by decide⟩) 128 (⟨134410053,209715200,by decide,by decide⟩ : ℚ) (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5017_valid endpointValue5018_valid endpointPass5017_10
theorem atomReplay5017 : Numerics.SpanFeatureBounds (atomOwner ⟨5017,by decide⟩) (atomSpan ⟨5017,by decide⟩) (atomLeft ⟨5017,by decide⟩) (atomRight ⟨5017,by decide⟩) := by
  have hs : atomSpan ⟨5017,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5017,by decide⟩ = (⟨134410053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5017,by decide⟩ = (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5017_0_0j0
  · exact n5017_0_0j1
  · exact n5017_0_0j2
  · exact n5017_0_0j3
  · exact n5017_0_0j4
  · exact n5017_0_0j5
  · exact n5017_0_0j6
  · exact n5017_0_0j7
  · exact n5017_0_0j8
  · exact n5017_0_0j9
  · exact n5017_0_0j10
private theorem n5018_0_0j0 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t0
private theorem n5018_0_0j1 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t1
private theorem n5018_0_0j2 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t2
private theorem n5018_0_0j3 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t3
private theorem n5018_0_0j5 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t5
private theorem n5018_0_0j6 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5018_0_0v (fun _ => activeSpan128) n5018_0_0t6
private theorem n5018_0_0j7 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t7
private theorem n5018_0_0j8 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t8
private theorem n5018_0_0j9 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5018_0_0v (by simp) n5018_0_0t9
private theorem n5018_0_0j4 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5018_valid endpointValue5019_valid endpointPass5018_4
private theorem n5018_0_0j10 : SpanFeatureComponent (atomOwner ⟨5018,by decide⟩) 128 (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) (⟨453644947,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5018_valid endpointValue5019_valid endpointPass5018_10
theorem atomReplay5018 : Numerics.SpanFeatureBounds (atomOwner ⟨5018,by decide⟩) (atomSpan ⟨5018,by decide⟩) (atomLeft ⟨5018,by decide⟩) (atomRight ⟨5018,by decide⟩) := by
  have hs : atomSpan ⟨5018,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5018,by decide⟩ = (⟨29032923509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5018,by decide⟩ = (⟨453644947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5018_0_0j0
  · exact n5018_0_0j1
  · exact n5018_0_0j2
  · exact n5018_0_0j3
  · exact n5018_0_0j4
  · exact n5018_0_0j5
  · exact n5018_0_0j6
  · exact n5018_0_0j7
  · exact n5018_0_0j8
  · exact n5018_0_0j9
  · exact n5018_0_0j10
private theorem n5019_0_0j0 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t0
private theorem n5019_0_0j1 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t1
private theorem n5019_0_0j2 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t2
private theorem n5019_0_0j3 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t3
private theorem n5019_0_0j5 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t5
private theorem n5019_0_0j6 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5019_0_0v (fun _ => activeSpan128) n5019_0_0t6
private theorem n5019_0_0j7 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t7
private theorem n5019_0_0j8 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t8
private theorem n5019_0_0j9 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5019_0_0v (by simp) n5019_0_0t9
private theorem n5019_0_0j4 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5019_valid endpointValue5020_valid endpointPass5019_4
private theorem n5019_0_0j10 : SpanFeatureComponent (atomOwner ⟨5019,by decide⟩) 128 (⟨453644947,707788800,by decide,by decide⟩ : ℚ) (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5019_valid endpointValue5020_valid endpointPass5019_10
theorem atomReplay5019 : Numerics.SpanFeatureBounds (atomOwner ⟨5019,by decide⟩) (atomSpan ⟨5019,by decide⟩) (atomLeft ⟨5019,by decide⟩) (atomRight ⟨5019,by decide⟩) := by
  have hs : atomSpan ⟨5019,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5019,by decide⟩ = (⟨453644947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5019,by decide⟩ = (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5019_0_0j0
  · exact n5019_0_0j1
  · exact n5019_0_0j2
  · exact n5019_0_0j3
  · exact n5019_0_0j4
  · exact n5019_0_0j5
  · exact n5019_0_0j6
  · exact n5019_0_0j7
  · exact n5019_0_0j8
  · exact n5019_0_0j9
  · exact n5019_0_0j10
private theorem n5020_0_0j0 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t0
private theorem n5020_0_0j1 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t1
private theorem n5020_0_0j2 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t2
private theorem n5020_0_0j3 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t3
private theorem n5020_0_0j5 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t5
private theorem n5020_0_0j6 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5020_0_0v (fun _ => activeSpan128) n5020_0_0t6
private theorem n5020_0_0j7 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t7
private theorem n5020_0_0j8 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t8
private theorem n5020_0_0j9 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5020_0_0v (by simp) n5020_0_0t9
private theorem n5020_0_0j4 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5020_valid endpointValue5021_valid endpointPass5020_4
private theorem n5020_0_0j10 : SpanFeatureComponent (atomOwner ⟨5020,by decide⟩) 128 (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5020_valid endpointValue5021_valid endpointPass5020_10
theorem atomReplay5020 : Numerics.SpanFeatureBounds (atomOwner ⟨5020,by decide⟩) (atomSpan ⟨5020,by decide⟩) (atomLeft ⟨5020,by decide⟩) (atomRight ⟨5020,by decide⟩) := by
  have hs : atomSpan ⟨5020,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5020,by decide⟩ = (⟨1075319657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5020,by decide⟩ = (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5020_0_0j0
  · exact n5020_0_0j1
  · exact n5020_0_0j2
  · exact n5020_0_0j3
  · exact n5020_0_0j4
  · exact n5020_0_0j5
  · exact n5020_0_0j6
  · exact n5020_0_0j7
  · exact n5020_0_0j8
  · exact n5020_0_0j9
  · exact n5020_0_0j10
private theorem n5021_0_0j0 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t0
private theorem n5021_0_0j1 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t1
private theorem n5021_0_0j2 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t2
private theorem n5021_0_0j3 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t3
private theorem n5021_0_0j5 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t5
private theorem n5021_0_0j6 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5021_0_0v (fun _ => activeSpan128) n5021_0_0t6
private theorem n5021_0_0j7 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t7
private theorem n5021_0_0j8 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t8
private theorem n5021_0_0j9 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5021_0_0v (by simp) n5021_0_0t9
private theorem n5021_0_0j4 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5021_valid endpointValue5022_valid endpointPass5021_4
private theorem n5021_0_0j10 : SpanFeatureComponent (atomOwner ⟨5021,by decide⟩) 128 (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5021_valid endpointValue5022_valid endpointPass5021_10
theorem atomReplay5021 : Numerics.SpanFeatureBounds (atomOwner ⟨5021,by decide⟩) (atomSpan ⟨5021,by decide⟩) (atomLeft ⟨5021,by decide⟩) (atomRight ⟨5021,by decide⟩) := by
  have hs : atomSpan ⟨5021,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5021,by decide⟩ = (⟨3629248237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5021,by decide⟩ = (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5021_0_0j0
  · exact n5021_0_0j1
  · exact n5021_0_0j2
  · exact n5021_0_0j3
  · exact n5021_0_0j4
  · exact n5021_0_0j5
  · exact n5021_0_0j6
  · exact n5021_0_0j7
  · exact n5021_0_0j8
  · exact n5021_0_0j9
  · exact n5021_0_0j10
private theorem n5022_0_0j0 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t0
private theorem n5022_0_0j1 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t1
private theorem n5022_0_0j2 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t2
private theorem n5022_0_0j3 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t3
private theorem n5022_0_0j5 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t5
private theorem n5022_0_0j6 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5022_0_0v (fun _ => activeSpan128) n5022_0_0t6
private theorem n5022_0_0j7 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t7
private theorem n5022_0_0j8 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t8
private theorem n5022_0_0j9 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5022_0_0v (by simp) n5022_0_0t9
private theorem n5022_0_0j4 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5022_valid endpointValue5023_valid endpointPass5022_4
private theorem n5022_0_0j10 : SpanFeatureComponent (atomOwner ⟨5022,by decide⟩) 128 (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) (⟨2100311,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5022_valid endpointValue5023_valid endpointPass5022_10
theorem atomReplay5022 : Numerics.SpanFeatureBounds (atomOwner ⟨5022,by decide⟩) (atomSpan ⟨5022,by decide⟩) (atomLeft ⟨5022,by decide⟩) (atomRight ⟨5022,by decide⟩) := by
  have hs : atomSpan ⟨5022,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5022,by decide⟩ = (⟨29034342073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5022,by decide⟩ = (⟨2100311,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5022_0_0j0
  · exact n5022_0_0j1
  · exact n5022_0_0j2
  · exact n5022_0_0j3
  · exact n5022_0_0j4
  · exact n5022_0_0j5
  · exact n5022_0_0j6
  · exact n5022_0_0j7
  · exact n5022_0_0j8
  · exact n5022_0_0j9
  · exact n5022_0_0j10
private theorem n5023_0_0j0 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t0
private theorem n5023_0_0j1 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t1
private theorem n5023_0_0j2 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t2
private theorem n5023_0_0j3 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t3
private theorem n5023_0_0j5 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t5
private theorem n5023_0_0j6 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5023_0_0v (fun _ => activeSpan128) n5023_0_0t6
private theorem n5023_0_0j7 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t7
private theorem n5023_0_0j8 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t8
private theorem n5023_0_0j9 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5023_0_0v (by simp) n5023_0_0t9
private theorem n5023_0_0j4 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5023_valid endpointValue5024_valid endpointPass5023_4
private theorem n5023_0_0j10 : SpanFeatureComponent (atomOwner ⟨5023,by decide⟩) 128 (⟨2100311,3276800,by decide,by decide⟩ : ℚ) (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5023_valid endpointValue5024_valid endpointPass5023_10
theorem atomReplay5023 : Numerics.SpanFeatureBounds (atomOwner ⟨5023,by decide⟩) (atomSpan ⟨5023,by decide⟩) (atomLeft ⟨5023,by decide⟩) (atomRight ⟨5023,by decide⟩) := by
  have hs : atomSpan ⟨5023,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5023,by decide⟩ = (⟨2100311,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5023,by decide⟩ = (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5023_0_0j0
  · exact n5023_0_0j1
  · exact n5023_0_0j2
  · exact n5023_0_0j3
  · exact n5023_0_0j4
  · exact n5023_0_0j5
  · exact n5023_0_0j6
  · exact n5023_0_0j7
  · exact n5023_0_0j8
  · exact n5023_0_0j9
  · exact n5023_0_0j10

theorem replayPart156 : CoversIndices AtomReplayed 4992 5024 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4992 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4992
  · intro h
    exact atomReplay4993
  · intro h
    exact atomReplay4994
  · intro h
    exact atomReplay4995
  · intro h
    exact atomReplay4996
  · intro h
    exact atomReplay4997
  · intro h
    exact atomReplay4998
  · intro h
    exact atomReplay4999
  · intro h
    exact atomReplay5000
  · intro h
    exact atomReplay5001
  · intro h
    exact atomReplay5002
  · intro h
    exact atomReplay5003
  · intro h
    exact atomReplay5004
  · intro h
    exact atomReplay5005
  · intro h
    exact atomReplay5006
  · intro h
    exact atomReplay5007
  · intro h
    exact atomReplay5008
  · intro h
    exact atomReplay5009
  · intro h
    exact atomReplay5010
  · intro h
    exact atomReplay5011
  · intro h
    exact atomReplay5012
  · intro h
    exact atomReplay5013
  · intro h
    exact atomReplay5014
  · intro h
    exact atomReplay5015
  · intro h
    exact atomReplay5016
  · intro h
    exact atomReplay5017
  · intro h
    exact atomReplay5018
  · intro h
    exact atomReplay5019
  · intro h
    exact atomReplay5020
  · intro h
    exact atomReplay5021
  · intro h
    exact atomReplay5022
  · intro h
    exact atomReplay5023
end Frankl.CertificateFeature
