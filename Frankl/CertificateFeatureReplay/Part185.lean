import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part185
import Frankl.CertificateFeatureReplay.Part183
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5920_0_0j0 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t0
private theorem n5920_0_0j1 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t1
private theorem n5920_0_0j2 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t2
private theorem n5920_0_0j3 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t3
private theorem n5920_0_0j5 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t5
private theorem n5920_0_0j6 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5920_0_0v (fun _ => activeSpan129) n5920_0_0t6
private theorem n5920_0_0j7 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t7
private theorem n5920_0_0j8 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t8
private theorem n5920_0_0j9 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5920_0_0v (by simp) n5920_0_0t9
private theorem n5920_0_0j4 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5920_valid endpointValue5921_valid endpointPass5920_4
private theorem n5920_0_0j10 : SpanFeatureComponent (atomOwner ⟨5920,by decide⟩) 129 (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5920_valid endpointValue5921_valid endpointPass5920_10
theorem atomReplay5920 : Numerics.SpanFeatureBounds (atomOwner ⟨5920,by decide⟩) (atomSpan ⟨5920,by decide⟩) (atomLeft ⟨5920,by decide⟩) (atomRight ⟨5920,by decide⟩) := by
  have hs : atomSpan ⟨5920,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5920,by decide⟩ = (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5920,by decide⟩ = (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5920_0_0j0
  · exact n5920_0_0j1
  · exact n5920_0_0j2
  · exact n5920_0_0j3
  · exact n5920_0_0j4
  · exact n5920_0_0j5
  · exact n5920_0_0j6
  · exact n5920_0_0j7
  · exact n5920_0_0j8
  · exact n5920_0_0j9
  · exact n5920_0_0j10
private theorem n5921_0_0j0 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t0
private theorem n5921_0_0j1 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t1
private theorem n5921_0_0j2 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t2
private theorem n5921_0_0j3 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t3
private theorem n5921_0_0j5 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t5
private theorem n5921_0_0j6 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5921_0_0v (fun _ => activeSpan129) n5921_0_0t6
private theorem n5921_0_0j7 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t7
private theorem n5921_0_0j8 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t8
private theorem n5921_0_0j9 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5921_0_0v (by simp) n5921_0_0t9
private theorem n5921_0_0j4 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5921_valid endpointValue5922_valid endpointPass5921_4
private theorem n5921_0_0j10 : SpanFeatureComponent (atomOwner ⟨5921,by decide⟩) 129 (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5921_valid endpointValue5922_valid endpointPass5921_10
theorem atomReplay5921 : Numerics.SpanFeatureBounds (atomOwner ⟨5921,by decide⟩) (atomSpan ⟨5921,by decide⟩) (atomLeft ⟨5921,by decide⟩) (atomRight ⟨5921,by decide⟩) := by
  have hs : atomSpan ⟨5921,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5921,by decide⟩ = (⟨3672058483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5921,by decide⟩ = (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5921_0_0j0
  · exact n5921_0_0j1
  · exact n5921_0_0j2
  · exact n5921_0_0j3
  · exact n5921_0_0j4
  · exact n5921_0_0j5
  · exact n5921_0_0j6
  · exact n5921_0_0j7
  · exact n5921_0_0j8
  · exact n5921_0_0j9
  · exact n5921_0_0j10
private theorem n5922_0_0j0 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t0
private theorem n5922_0_0j1 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t1
private theorem n5922_0_0j2 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t2
private theorem n5922_0_0j3 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t3
private theorem n5922_0_0j5 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t5
private theorem n5922_0_0j6 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5922_0_0v (fun _ => activeSpan129) n5922_0_0t6
private theorem n5922_0_0j7 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t7
private theorem n5922_0_0j8 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t8
private theorem n5922_0_0j9 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5922_0_0v (by simp) n5922_0_0t9
private theorem n5922_0_0j4 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5922_valid endpointValue5923_valid endpointPass5922_4
private theorem n5922_0_0j10 : SpanFeatureComponent (atomOwner ⟨5922,by decide⟩) 129 (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) (⟨17000743,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5922_valid endpointValue5923_valid endpointPass5922_10
theorem atomReplay5922 : Numerics.SpanFeatureBounds (atomOwner ⟨5922,by decide⟩) (atomSpan ⟨5922,by decide⟩) (atomLeft ⟨5922,by decide⟩) (atomRight ⟨5922,by decide⟩) := by
  have hs : atomSpan ⟨5922,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5922,by decide⟩ = (⟨5875375241,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5922,by decide⟩ = (⟨17000743,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5922_0_0j0
  · exact n5922_0_0j1
  · exact n5922_0_0j2
  · exact n5922_0_0j3
  · exact n5922_0_0j4
  · exact n5922_0_0j5
  · exact n5922_0_0j6
  · exact n5922_0_0j7
  · exact n5922_0_0j8
  · exact n5922_0_0j9
  · exact n5922_0_0j10
private theorem n5923_0_0j0 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t0
private theorem n5923_0_0j1 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t1
private theorem n5923_0_0j2 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t2
private theorem n5923_0_0j3 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t3
private theorem n5923_0_0j5 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t5
private theorem n5923_0_0j6 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5923_0_0v (fun _ => activeSpan129) n5923_0_0t6
private theorem n5923_0_0j7 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t7
private theorem n5923_0_0j8 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t8
private theorem n5923_0_0j9 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5923_0_0v (by simp) n5923_0_0t9
private theorem n5923_0_0j4 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5923_valid endpointValue5924_valid endpointPass5923_4
private theorem n5923_0_0j10 : SpanFeatureComponent (atomOwner ⟨5923,by decide⟩) 129 (⟨17000743,26214400,by decide,by decide⟩ : ℚ) (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5923_valid endpointValue5924_valid endpointPass5923_10
theorem atomReplay5923 : Numerics.SpanFeatureBounds (atomOwner ⟨5923,by decide⟩) (atomSpan ⟨5923,by decide⟩) (atomLeft ⟨5923,by decide⟩) (atomRight ⟨5923,by decide⟩) := by
  have hs : atomSpan ⟨5923,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5923,by decide⟩ = (⟨17000743,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5923,by decide⟩ = (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5923_0_0j0
  · exact n5923_0_0j1
  · exact n5923_0_0j2
  · exact n5923_0_0j3
  · exact n5923_0_0j4
  · exact n5923_0_0j5
  · exact n5923_0_0j6
  · exact n5923_0_0j7
  · exact n5923_0_0j8
  · exact n5923_0_0j9
  · exact n5923_0_0j10
private theorem n5924_0_0j0 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t0
private theorem n5924_0_0j1 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t1
private theorem n5924_0_0j2 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t2
private theorem n5924_0_0j3 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t3
private theorem n5924_0_0j5 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t5
private theorem n5924_0_0j6 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5924_0_0v (fun _ => activeSpan129) n5924_0_0t6
private theorem n5924_0_0j7 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t7
private theorem n5924_0_0j8 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t8
private theorem n5924_0_0j9 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5924_0_0v (by simp) n5924_0_0t9
private theorem n5924_0_0j4 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5924_valid endpointValue5925_valid endpointPass5924_4
private theorem n5924_0_0j10 : SpanFeatureComponent (atomOwner ⟨5924,by decide⟩) 129 (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5924_valid endpointValue5925_valid endpointPass5924_10
theorem atomReplay5924 : Numerics.SpanFeatureBounds (atomOwner ⟨5924,by decide⟩) (atomSpan ⟨5924,by decide⟩) (atomLeft ⟨5924,by decide⟩) (atomRight ⟨5924,by decide⟩) := by
  have hs : atomSpan ⟨5924,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5924,by decide⟩ = (⟨5875538191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5924,by decide⟩ = (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5924_0_0j0
  · exact n5924_0_0j1
  · exact n5924_0_0j2
  · exact n5924_0_0j3
  · exact n5924_0_0j4
  · exact n5924_0_0j5
  · exact n5924_0_0j6
  · exact n5924_0_0j7
  · exact n5924_0_0j8
  · exact n5924_0_0j9
  · exact n5924_0_0j10
private theorem n5925_0_0j0 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t0
private theorem n5925_0_0j1 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t1
private theorem n5925_0_0j2 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t2
private theorem n5925_0_0j3 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t3
private theorem n5925_0_0j5 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t5
private theorem n5925_0_0j6 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5925_0_0v (fun _ => activeSpan129) n5925_0_0t6
private theorem n5925_0_0j7 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t7
private theorem n5925_0_0j8 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t8
private theorem n5925_0_0j9 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5925_0_0v (by simp) n5925_0_0t9
private theorem n5925_0_0j4 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5925_valid endpointValue5926_valid endpointPass5925_4
private theorem n5925_0_0j10 : SpanFeatureComponent (atomOwner ⟨5925,by decide⟩) 129 (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5925_valid endpointValue5926_valid endpointPass5925_10
theorem atomReplay5925 : Numerics.SpanFeatureBounds (atomOwner ⟨5925,by decide⟩) (atomSpan ⟨5925,by decide⟩) (atomLeft ⟨5925,by decide⟩) (atomRight ⟨5925,by decide⟩) := by
  have hs : atomSpan ⟨5925,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5925,by decide⟩ = (⟨3672262169,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5925,by decide⟩ = (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5925_0_0j0
  · exact n5925_0_0j1
  · exact n5925_0_0j2
  · exact n5925_0_0j3
  · exact n5925_0_0j4
  · exact n5925_0_0j5
  · exact n5925_0_0j6
  · exact n5925_0_0j7
  · exact n5925_0_0j8
  · exact n5925_0_0j9
  · exact n5925_0_0j10
private theorem n5926_0_0j0 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t0
private theorem n5926_0_0j1 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t1
private theorem n5926_0_0j2 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t2
private theorem n5926_0_0j3 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t3
private theorem n5926_0_0j5 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t5
private theorem n5926_0_0j6 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5926_0_0v (fun _ => activeSpan129) n5926_0_0t6
private theorem n5926_0_0j7 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t7
private theorem n5926_0_0j8 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t8
private theorem n5926_0_0j9 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5926_0_0v (by simp) n5926_0_0t9
private theorem n5926_0_0j4 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5926_valid endpointValue5927_valid endpointPass5926_4
private theorem n5926_0_0j10 : SpanFeatureComponent (atomOwner ⟨5926,by decide⟩) 129 (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) (⟨1434517,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5926_valid endpointValue5927_valid endpointPass5926_10
theorem atomReplay5926 : Numerics.SpanFeatureBounds (atomOwner ⟨5926,by decide⟩) (atomSpan ⟨5926,by decide⟩) (atomLeft ⟨5926,by decide⟩) (atomRight ⟨5926,by decide⟩) := by
  have hs : atomSpan ⟨5926,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5926,by decide⟩ = (⟨1088092707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5926,by decide⟩ = (⟨1434517,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5926_0_0j0
  · exact n5926_0_0j1
  · exact n5926_0_0j2
  · exact n5926_0_0j3
  · exact n5926_0_0j4
  · exact n5926_0_0j5
  · exact n5926_0_0j6
  · exact n5926_0_0j7
  · exact n5926_0_0j8
  · exact n5926_0_0j9
  · exact n5926_0_0j10
private theorem n5927_0_0j0 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t0
private theorem n5927_0_0j1 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t1
private theorem n5927_0_0j2 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t2
private theorem n5927_0_0j3 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t3
private theorem n5927_0_0j5 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t5
private theorem n5927_0_0j6 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5927_0_0v (fun _ => activeSpan129) n5927_0_0t6
private theorem n5927_0_0j7 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t7
private theorem n5927_0_0j8 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t8
private theorem n5927_0_0j9 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5927_0_0v (by simp) n5927_0_0t9
private theorem n5927_0_0j4 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5927_valid endpointValue5928_valid endpointPass5927_4
private theorem n5927_0_0j10 : SpanFeatureComponent (atomOwner ⟨5927,by decide⟩) 129 (⟨1434517,2211840,by decide,by decide⟩ : ℚ) (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5927_valid endpointValue5928_valid endpointPass5927_10
theorem atomReplay5927 : Numerics.SpanFeatureBounds (atomOwner ⟨5927,by decide⟩) (atomSpan ⟨5927,by decide⟩) (atomLeft ⟨5927,by decide⟩) (atomRight ⟨5927,by decide⟩) := by
  have hs : atomSpan ⟨5927,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5927,by decide⟩ = (⟨1434517,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5927,by decide⟩ = (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5927_0_0j0
  · exact n5927_0_0j1
  · exact n5927_0_0j2
  · exact n5927_0_0j3
  · exact n5927_0_0j4
  · exact n5927_0_0j5
  · exact n5927_0_0j6
  · exact n5927_0_0j7
  · exact n5927_0_0j8
  · exact n5927_0_0j9
  · exact n5927_0_0j10
private theorem n5928_0_0j0 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t0
private theorem n5928_0_0j1 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t1
private theorem n5928_0_0j2 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t2
private theorem n5928_0_0j3 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t3
private theorem n5928_0_0j5 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t5
private theorem n5928_0_0j6 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5928_0_0v (fun _ => activeSpan129) n5928_0_0t6
private theorem n5928_0_0j7 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t7
private theorem n5928_0_0j8 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t8
private theorem n5928_0_0j9 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5928_0_0v (by simp) n5928_0_0t9
private theorem n5928_0_0j4 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5928_valid endpointValue5929_valid endpointPass5928_4
private theorem n5928_0_0j10 : SpanFeatureComponent (atomOwner ⟨5928,by decide⟩) 129 (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) (⟨27203441,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5928_valid endpointValue5929_valid endpointPass5928_10
theorem atomReplay5928 : Numerics.SpanFeatureBounds (atomOwner ⟨5928,by decide⟩) (atomSpan ⟨5928,by decide⟩) (atomLeft ⟨5928,by decide⟩) (atomRight ⟨5928,by decide⟩) := by
  have hs : atomSpan ⟨5928,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5928,by decide⟩ = (⟨29379312559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5928,by decide⟩ = (⟨27203441,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5928_0_0j0
  · exact n5928_0_0j1
  · exact n5928_0_0j2
  · exact n5928_0_0j3
  · exact n5928_0_0j4
  · exact n5928_0_0j5
  · exact n5928_0_0j6
  · exact n5928_0_0j7
  · exact n5928_0_0j8
  · exact n5928_0_0j9
  · exact n5928_0_0j10
private theorem n5929_0_0j0 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t0
private theorem n5929_0_0j1 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t1
private theorem n5929_0_0j2 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t2
private theorem n5929_0_0j3 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t3
private theorem n5929_0_0j5 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t5
private theorem n5929_0_0j6 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5929_0_0v (fun _ => activeSpan129) n5929_0_0t6
private theorem n5929_0_0j7 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t7
private theorem n5929_0_0j8 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t8
private theorem n5929_0_0j9 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5929_0_0v (by simp) n5929_0_0t9
private theorem n5929_0_0j4 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5929_valid endpointValue5930_valid endpointPass5929_4
private theorem n5929_0_0j10 : SpanFeatureComponent (atomOwner ⟨5929,by decide⟩) 129 (⟨27203441,41943040,by decide,by decide⟩ : ℚ) (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5929_valid endpointValue5930_valid endpointPass5929_10
theorem atomReplay5929 : Numerics.SpanFeatureBounds (atomOwner ⟨5929,by decide⟩) (atomSpan ⟨5929,by decide⟩) (atomLeft ⟨5929,by decide⟩) (atomRight ⟨5929,by decide⟩) := by
  have hs : atomSpan ⟨5929,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5929,by decide⟩ = (⟨27203441,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5929,by decide⟩ = (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5929_0_0j0
  · exact n5929_0_0j1
  · exact n5929_0_0j2
  · exact n5929_0_0j3
  · exact n5929_0_0j4
  · exact n5929_0_0j5
  · exact n5929_0_0j6
  · exact n5929_0_0j7
  · exact n5929_0_0j8
  · exact n5929_0_0j9
  · exact n5929_0_0j10
private theorem n5930_0_0j0 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t0
private theorem n5930_0_0j1 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t1
private theorem n5930_0_0j2 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t2
private theorem n5930_0_0j3 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t3
private theorem n5930_0_0j5 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t5
private theorem n5930_0_0j6 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5930_0_0v (fun _ => activeSpan129) n5930_0_0t6
private theorem n5930_0_0j7 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t7
private theorem n5930_0_0j8 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t8
private theorem n5930_0_0j9 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5930_0_0v (by simp) n5930_0_0t9
private theorem n5930_0_0j4 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5930_valid endpointValue5931_valid endpointPass5930_4
private theorem n5930_0_0j10 : SpanFeatureComponent (atomOwner ⟨5930,by decide⟩) 129 (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) (⟨459070651,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5930_valid endpointValue5931_valid endpointPass5930_10
theorem atomReplay5930 : Numerics.SpanFeatureBounds (atomOwner ⟨5930,by decide⟩) (atomSpan ⟨5930,by decide⟩) (atomLeft ⟨5930,by decide⟩) (atomRight ⟨5930,by decide⟩) := by
  have hs : atomSpan ⟨5930,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5930,by decide⟩ = (⟨29380119317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5930,by decide⟩ = (⟨459070651,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5930_0_0j0
  · exact n5930_0_0j1
  · exact n5930_0_0j2
  · exact n5930_0_0j3
  · exact n5930_0_0j4
  · exact n5930_0_0j5
  · exact n5930_0_0j6
  · exact n5930_0_0j7
  · exact n5930_0_0j8
  · exact n5930_0_0j9
  · exact n5930_0_0j10
private theorem n5931_0_0j0 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t0
private theorem n5931_0_0j1 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t1
private theorem n5931_0_0j2 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t2
private theorem n5931_0_0j3 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t3
private theorem n5931_0_0j5 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t5
private theorem n5931_0_0j6 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5931_0_0v (fun _ => activeSpan129) n5931_0_0t6
private theorem n5931_0_0j7 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t7
private theorem n5931_0_0j8 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t8
private theorem n5931_0_0j9 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5931_0_0v (by simp) n5931_0_0t9
private theorem n5931_0_0j4 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5931_valid endpointValue5932_valid endpointPass5931_4
private theorem n5931_0_0j10 : SpanFeatureComponent (atomOwner ⟨5931,by decide⟩) 129 (⟨459070651,707788800,by decide,by decide⟩ : ℚ) (⟨217636469,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5931_valid endpointValue5932_valid endpointPass5931_10
theorem atomReplay5931 : Numerics.SpanFeatureBounds (atomOwner ⟨5931,by decide⟩) (atomSpan ⟨5931,by decide⟩) (atomLeft ⟨5931,by decide⟩) (atomRight ⟨5931,by decide⟩) := by
  have hs : atomSpan ⟨5931,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5931,by decide⟩ = (⟨459070651,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5931,by decide⟩ = (⟨217636469,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5931_0_0j0
  · exact n5931_0_0j1
  · exact n5931_0_0j2
  · exact n5931_0_0j3
  · exact n5931_0_0j4
  · exact n5931_0_0j5
  · exact n5931_0_0j6
  · exact n5931_0_0j7
  · exact n5931_0_0j8
  · exact n5931_0_0j9
  · exact n5931_0_0j10
private theorem n5932_0_0j0 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t0
private theorem n5932_0_0j1 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t1
private theorem n5932_0_0j2 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t2
private theorem n5932_0_0j3 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t3
private theorem n5932_0_0j5 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t5
private theorem n5932_0_0j6 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5932_0_0v (fun _ => activeSpan129) n5932_0_0t6
private theorem n5932_0_0j7 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t7
private theorem n5932_0_0j8 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t8
private theorem n5932_0_0j9 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5932_0_0v (by simp) n5932_0_0t9
private theorem n5932_0_0j4 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5932_valid endpointValue5933_valid endpointPass5932_4
private theorem n5932_0_0j10 : SpanFeatureComponent (atomOwner ⟨5932,by decide⟩) 129 (⟨217636469,335544320,by decide,by decide⟩ : ℚ) (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5932_valid endpointValue5933_valid endpointPass5932_10
theorem atomReplay5932 : Numerics.SpanFeatureBounds (atomOwner ⟨5932,by decide⟩) (atomSpan ⟨5932,by decide⟩) (atomLeft ⟨5932,by decide⟩) (atomRight ⟨5932,by decide⟩) := by
  have hs : atomSpan ⟨5932,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5932,by decide⟩ = (⟨217636469,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5932,by decide⟩ = (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5932_0_0j0
  · exact n5932_0_0j1
  · exact n5932_0_0j2
  · exact n5932_0_0j3
  · exact n5932_0_0j4
  · exact n5932_0_0j5
  · exact n5932_0_0j6
  · exact n5932_0_0j7
  · exact n5932_0_0j8
  · exact n5932_0_0j9
  · exact n5932_0_0j10
private theorem n5933_0_0j0 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t0
private theorem n5933_0_0j1 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t1
private theorem n5933_0_0j2 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t2
private theorem n5933_0_0j3 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t3
private theorem n5933_0_0j5 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t5
private theorem n5933_0_0j6 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5933_0_0v (fun _ => activeSpan129) n5933_0_0t6
private theorem n5933_0_0j7 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t7
private theorem n5933_0_0j8 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t8
private theorem n5933_0_0j9 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5933_0_0v (by simp) n5933_0_0t9
private theorem n5933_0_0j4 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5933_valid endpointValue5934_valid endpointPass5933_4
private theorem n5933_0_0j10 : SpanFeatureComponent (atomOwner ⟨5933,by decide⟩) 129 (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5933_valid endpointValue5934_valid endpointPass5933_10
theorem atomReplay5933 : Numerics.SpanFeatureBounds (atomOwner ⟨5933,by decide⟩) (atomSpan ⟨5933,by decide⟩) (atomLeft ⟨5933,by decide⟩) (atomRight ⟨5933,by decide⟩) := by
  have hs : atomSpan ⟨5933,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5933,by decide⟩ = (⟨3672665533,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5933,by decide⟩ = (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5933_0_0j0
  · exact n5933_0_0j1
  · exact n5933_0_0j2
  · exact n5933_0_0j3
  · exact n5933_0_0j4
  · exact n5933_0_0j5
  · exact n5933_0_0j6
  · exact n5933_0_0j7
  · exact n5933_0_0j8
  · exact n5933_0_0j9
  · exact n5933_0_0j10
private theorem n5934_0_0j0 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t0
private theorem n5934_0_0j1 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t1
private theorem n5934_0_0j2 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t2
private theorem n5934_0_0j3 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t3
private theorem n5934_0_0j5 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t5
private theorem n5934_0_0j6 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5934_0_0v (fun _ => activeSpan129) n5934_0_0t6
private theorem n5934_0_0j7 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t7
private theorem n5934_0_0j8 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t8
private theorem n5934_0_0j9 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5934_0_0v (by simp) n5934_0_0t9
private theorem n5934_0_0j4 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5934_valid endpointValue5935_valid endpointPass5934_4
private theorem n5934_0_0j10 : SpanFeatureComponent (atomOwner ⟨5934,by decide⟩) 129 (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) (⟨2125443,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5934_valid endpointValue5935_valid endpointPass5934_10
theorem atomReplay5934 : Numerics.SpanFeatureBounds (atomOwner ⟨5934,by decide⟩) (atomSpan ⟨5934,by decide⟩) (atomLeft ⟨5934,by decide⟩) (atomRight ⟨5934,by decide⟩) := by
  have hs : atomSpan ⟨5934,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5934,by decide⟩ = (⟨5876344901,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5934,by decide⟩ = (⟨2125443,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5934_0_0j0
  · exact n5934_0_0j1
  · exact n5934_0_0j2
  · exact n5934_0_0j3
  · exact n5934_0_0j4
  · exact n5934_0_0j5
  · exact n5934_0_0j6
  · exact n5934_0_0j7
  · exact n5934_0_0j8
  · exact n5934_0_0j9
  · exact n5934_0_0j10
private theorem n5935_0_0j0 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t0
private theorem n5935_0_0j1 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t1
private theorem n5935_0_0j2 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t2
private theorem n5935_0_0j3 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t3
private theorem n5935_0_0j5 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t5
private theorem n5935_0_0j6 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5935_0_0v (fun _ => activeSpan129) n5935_0_0t6
private theorem n5935_0_0j7 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t7
private theorem n5935_0_0j8 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t8
private theorem n5935_0_0j9 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5935_0_0v (by simp) n5935_0_0t9
private theorem n5935_0_0j4 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5935_valid endpointValue5936_valid endpointPass5935_4
private theorem n5935_0_0j10 : SpanFeatureComponent (atomOwner ⟨5935,by decide⟩) 129 (⟨2125443,3276800,by decide,by decide⟩ : ℚ) (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5935_valid endpointValue5936_valid endpointPass5935_10
theorem atomReplay5935 : Numerics.SpanFeatureBounds (atomOwner ⟨5935,by decide⟩) (atomSpan ⟨5935,by decide⟩) (atomLeft ⟨5935,by decide⟩) (atomRight ⟨5935,by decide⟩) := by
  have hs : atomSpan ⟨5935,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5935,by decide⟩ = (⟨2125443,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5935,by decide⟩ = (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5935_0_0j0
  · exact n5935_0_0j1
  · exact n5935_0_0j2
  · exact n5935_0_0j3
  · exact n5935_0_0j4
  · exact n5935_0_0j5
  · exact n5935_0_0j6
  · exact n5935_0_0j7
  · exact n5935_0_0j8
  · exact n5935_0_0j9
  · exact n5935_0_0j10
private theorem n5936_0_0j0 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t0
private theorem n5936_0_0j1 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t1
private theorem n5936_0_0j2 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t2
private theorem n5936_0_0j3 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t3
private theorem n5936_0_0j5 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t5
private theorem n5936_0_0j6 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5936_0_0v (fun _ => activeSpan129) n5936_0_0t6
private theorem n5936_0_0j7 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t7
private theorem n5936_0_0j8 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t8
private theorem n5936_0_0j9 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5936_0_0v (by simp) n5936_0_0t9
private theorem n5936_0_0j4 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5936_valid endpointValue5937_valid endpointPass5936_4
private theorem n5936_0_0j10 : SpanFeatureComponent (atomOwner ⟨5936,by decide⟩) 129 (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5936_valid endpointValue5937_valid endpointPass5936_10
theorem atomReplay5936 : Numerics.SpanFeatureBounds (atomOwner ⟨5936,by decide⟩) (atomSpan ⟨5936,by decide⟩) (atomLeft ⟨5936,by decide⟩) (atomRight ⟨5936,by decide⟩) := by
  have hs : atomSpan ⟨5936,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5936,by decide⟩ = (⟨29382522839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5936,by decide⟩ = (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5936_0_0j0
  · exact n5936_0_0j1
  · exact n5936_0_0j2
  · exact n5936_0_0j3
  · exact n5936_0_0j4
  · exact n5936_0_0j5
  · exact n5936_0_0j6
  · exact n5936_0_0j7
  · exact n5936_0_0j8
  · exact n5936_0_0j9
  · exact n5936_0_0j10
private theorem n5937_0_0j0 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t0
private theorem n5937_0_0j1 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t1
private theorem n5937_0_0j2 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t2
private theorem n5937_0_0j3 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t3
private theorem n5937_0_0j5 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t5
private theorem n5937_0_0j6 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5937_0_0v (fun _ => activeSpan129) n5937_0_0t6
private theorem n5937_0_0j7 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t7
private theorem n5937_0_0j8 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t8
private theorem n5937_0_0j9 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5937_0_0v (by simp) n5937_0_0t9
private theorem n5937_0_0j4 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5937_valid endpointValue5938_valid endpointPass5937_4
private theorem n5937_0_0j10 : SpanFeatureComponent (atomOwner ⟨5937,by decide⟩) 129 (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5937_valid endpointValue5938_valid endpointPass5937_10
theorem atomReplay5937 : Numerics.SpanFeatureBounds (atomOwner ⟨5937,by decide⟩) (atomSpan ⟨5937,by decide⟩) (atomLeft ⟨5937,by decide⟩) (atomRight ⟨5937,by decide⟩) := by
  have hs : atomSpan ⟨5937,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5937,by decide⟩ = (⟨734573023,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5937,by decide⟩ = (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5937_0_0j0
  · exact n5937_0_0j1
  · exact n5937_0_0j2
  · exact n5937_0_0j3
  · exact n5937_0_0j4
  · exact n5937_0_0j5
  · exact n5937_0_0j6
  · exact n5937_0_0j7
  · exact n5937_0_0j8
  · exact n5937_0_0j9
  · exact n5937_0_0j10
private theorem n5938_0_0j0 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t0
private theorem n5938_0_0j1 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t1
private theorem n5938_0_0j2 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t2
private theorem n5938_0_0j3 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t3
private theorem n5938_0_0j5 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t5
private theorem n5938_0_0j6 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5938_0_0v (fun _ => activeSpan129) n5938_0_0t6
private theorem n5938_0_0j7 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t7
private theorem n5938_0_0j8 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t8
private theorem n5938_0_0j9 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5938_0_0v (by simp) n5938_0_0t9
private theorem n5938_0_0j4 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5938_valid endpointValue5939_valid endpointPass5938_4
private theorem n5938_0_0j10 : SpanFeatureComponent (atomOwner ⟨5938,by decide⟩) 129 (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) (⟨91824109,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5938_valid endpointValue5939_valid endpointPass5938_10
theorem atomReplay5938 : Numerics.SpanFeatureBounds (atomOwner ⟨5938,by decide⟩) (atomSpan ⟨5938,by decide⟩) (atomLeft ⟨5938,by decide⟩) (atomRight ⟨5938,by decide⟩) := by
  have hs : atomSpan ⟨5938,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5938,by decide⟩ = (⟨1088271047,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5938,by decide⟩ = (⟨91824109,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5938_0_0j0
  · exact n5938_0_0j1
  · exact n5938_0_0j2
  · exact n5938_0_0j3
  · exact n5938_0_0j4
  · exact n5938_0_0j5
  · exact n5938_0_0j6
  · exact n5938_0_0j7
  · exact n5938_0_0j8
  · exact n5938_0_0j9
  · exact n5938_0_0j10
private theorem n5939_0_0j0 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t0
private theorem n5939_0_0j1 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t1
private theorem n5939_0_0j2 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t2
private theorem n5939_0_0j3 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t3
private theorem n5939_0_0j5 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t5
private theorem n5939_0_0j6 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5939_0_0v (fun _ => activeSpan129) n5939_0_0t6
private theorem n5939_0_0j7 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t7
private theorem n5939_0_0j8 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t8
private theorem n5939_0_0j9 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5939_0_0v (by simp) n5939_0_0t9
private theorem n5939_0_0j4 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5939_valid endpointValue5940_valid endpointPass5939_4
private theorem n5939_0_0j10 : SpanFeatureComponent (atomOwner ⟨5939,by decide⟩) 129 (⟨91824109,141557760,by decide,by decide⟩ : ℚ) (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5939_valid endpointValue5940_valid endpointPass5939_10
theorem atomReplay5939 : Numerics.SpanFeatureBounds (atomOwner ⟨5939,by decide⟩) (atomSpan ⟨5939,by decide⟩) (atomLeft ⟨5939,by decide⟩) (atomRight ⟨5939,by decide⟩) := by
  have hs : atomSpan ⟨5939,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5939,by decide⟩ = (⟨91824109,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5939,by decide⟩ = (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5939_0_0j0
  · exact n5939_0_0j1
  · exact n5939_0_0j2
  · exact n5939_0_0j3
  · exact n5939_0_0j4
  · exact n5939_0_0j5
  · exact n5939_0_0j6
  · exact n5939_0_0j7
  · exact n5939_0_0j8
  · exact n5939_0_0j9
  · exact n5939_0_0j10
private theorem n5940_0_0j0 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t0
private theorem n5940_0_0j1 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t1
private theorem n5940_0_0j2 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t2
private theorem n5940_0_0j3 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t3
private theorem n5940_0_0j5 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t5
private theorem n5940_0_0j6 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5940_0_0v (fun _ => activeSpan129) n5940_0_0t6
private theorem n5940_0_0j7 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t7
private theorem n5940_0_0j8 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t8
private theorem n5940_0_0j9 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5940_0_0v (by simp) n5940_0_0t9
private theorem n5940_0_0j4 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5940_valid endpointValue5941_valid endpointPass5940_4
private theorem n5940_0_0j10 : SpanFeatureComponent (atomOwner ⟨5940,by decide⟩) 129 (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) (⟨136039379,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5940_valid endpointValue5941_valid endpointPass5940_10
theorem atomReplay5940 : Numerics.SpanFeatureBounds (atomOwner ⟨5940,by decide⟩) (atomSpan ⟨5940,by decide⟩) (atomLeft ⟨5940,by decide⟩) (atomRight ⟨5940,by decide⟩) := by
  have hs : atomSpan ⟨5940,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5940,by decide⟩ = (⟨29384110747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5940,by decide⟩ = (⟨136039379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5940_0_0j0
  · exact n5940_0_0j1
  · exact n5940_0_0j2
  · exact n5940_0_0j3
  · exact n5940_0_0j4
  · exact n5940_0_0j5
  · exact n5940_0_0j6
  · exact n5940_0_0j7
  · exact n5940_0_0j8
  · exact n5940_0_0j9
  · exact n5940_0_0j10
private theorem n5941_0_0j0 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t0
private theorem n5941_0_0j1 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t1
private theorem n5941_0_0j2 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t2
private theorem n5941_0_0j3 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t3
private theorem n5941_0_0j5 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t5
private theorem n5941_0_0j6 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5941_0_0v (fun _ => activeSpan129) n5941_0_0t6
private theorem n5941_0_0j7 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t7
private theorem n5941_0_0j8 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t8
private theorem n5941_0_0j9 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5941_0_0v (by simp) n5941_0_0t9
private theorem n5941_0_0j4 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5941_valid endpointValue5942_valid endpointPass5941_4
private theorem n5941_0_0j10 : SpanFeatureComponent (atomOwner ⟨5941,by decide⟩) 129 (⟨136039379,209715200,by decide,by decide⟩ : ℚ) (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5941_valid endpointValue5942_valid endpointPass5941_10
theorem atomReplay5941 : Numerics.SpanFeatureBounds (atomOwner ⟨5941,by decide⟩) (atomSpan ⟨5941,by decide⟩) (atomLeft ⟨5941,by decide⟩) (atomRight ⟨5941,by decide⟩) := by
  have hs : atomSpan ⟨5941,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5941,by decide⟩ = (⟨136039379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5941,by decide⟩ = (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5941_0_0j0
  · exact n5941_0_0j1
  · exact n5941_0_0j2
  · exact n5941_0_0j3
  · exact n5941_0_0j4
  · exact n5941_0_0j5
  · exact n5941_0_0j6
  · exact n5941_0_0j7
  · exact n5941_0_0j8
  · exact n5941_0_0j9
  · exact n5941_0_0j10
private theorem n5942_0_0j0 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t0
private theorem n5942_0_0j1 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t1
private theorem n5942_0_0j2 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t2
private theorem n5942_0_0j3 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t3
private theorem n5942_0_0j5 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t5
private theorem n5942_0_0j6 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5942_0_0v (fun _ => activeSpan129) n5942_0_0t6
private theorem n5942_0_0j7 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t7
private theorem n5942_0_0j8 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t8
private theorem n5942_0_0j9 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5942_0_0v (by simp) n5942_0_0t9
private theorem n5942_0_0j4 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5942_valid endpointValue5943_valid endpointPass5942_4
private theorem n5942_0_0j10 : SpanFeatureComponent (atomOwner ⟨5942,by decide⟩) 129 (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) (⟨3503,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5942_valid endpointValue5943_valid endpointPass5942_10
theorem atomReplay5942 : Numerics.SpanFeatureBounds (atomOwner ⟨5942,by decide⟩) (atomSpan ⟨5942,by decide⟩) (atomLeft ⟨5942,by decide⟩) (atomRight ⟨5942,by decide⟩) := by
  have hs : atomSpan ⟨5942,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5942,by decide⟩ = (⟨1175396009,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5942,by decide⟩ = (⟨3503,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5942_0_0j0
  · exact n5942_0_0j1
  · exact n5942_0_0j2
  · exact n5942_0_0j3
  · exact n5942_0_0j4
  · exact n5942_0_0j5
  · exact n5942_0_0j6
  · exact n5942_0_0j7
  · exact n5942_0_0j8
  · exact n5942_0_0j9
  · exact n5942_0_0j10
private theorem n5943_0_0j0 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t0
private theorem n5943_0_0j1 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t1
private theorem n5943_0_0j2 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t2
private theorem n5943_0_0j3 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t3
private theorem n5943_0_0j5 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t5
private theorem n5943_0_0j6 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5943_0_0v (fun _ => activeSpan129) n5943_0_0t6
private theorem n5943_0_0j7 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t7
private theorem n5943_0_0j8 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t8
private theorem n5943_0_0j9 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5943_0_0v (by simp) n5943_0_0t9
private theorem n5943_0_0j4 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5943_valid endpointValue5944_valid endpointPass5943_4
private theorem n5943_0_0j10 : SpanFeatureComponent (atomOwner ⟨5943,by decide⟩) 129 (⟨3503,5400,by decide,by decide⟩ : ℚ) (⟨217671753,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5943_valid endpointValue5944_valid endpointPass5943_10
theorem atomReplay5943 : Numerics.SpanFeatureBounds (atomOwner ⟨5943,by decide⟩) (atomSpan ⟨5943,by decide⟩) (atomLeft ⟨5943,by decide⟩) (atomRight ⟨5943,by decide⟩) := by
  have hs : atomSpan ⟨5943,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5943,by decide⟩ = (⟨3503,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5943,by decide⟩ = (⟨217671753,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5943_0_0j0
  · exact n5943_0_0j1
  · exact n5943_0_0j2
  · exact n5943_0_0j3
  · exact n5943_0_0j4
  · exact n5943_0_0j5
  · exact n5943_0_0j6
  · exact n5943_0_0j7
  · exact n5943_0_0j8
  · exact n5943_0_0j9
  · exact n5943_0_0j10
private theorem n5944_0_0j0 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t0
private theorem n5944_0_0j1 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t1
private theorem n5944_0_0j2 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t2
private theorem n5944_0_0j3 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t3
private theorem n5944_0_0j5 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t5
private theorem n5944_0_0j6 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5944_0_0v (fun _ => activeSpan129) n5944_0_0t6
private theorem n5944_0_0j7 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t7
private theorem n5944_0_0j8 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t8
private theorem n5944_0_0j9 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5944_0_0v (by simp) n5944_0_0t9
private theorem n5944_0_0j4 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5944_valid endpointValue5945_valid endpointPass5944_4
private theorem n5944_0_0j10 : SpanFeatureComponent (atomOwner ⟨5944,by decide⟩) 129 (⟨217671753,335544320,by decide,by decide⟩ : ℚ) (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5944_valid endpointValue5945_valid endpointPass5944_10
theorem atomReplay5944 : Numerics.SpanFeatureBounds (atomOwner ⟨5944,by decide⟩) (atomSpan ⟨5944,by decide⟩) (atomLeft ⟨5944,by decide⟩) (atomRight ⟨5944,by decide⟩) := by
  have hs : atomSpan ⟨5944,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5944,by decide⟩ = (⟨217671753,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5944,by decide⟩ = (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5944_0_0j0
  · exact n5944_0_0j1
  · exact n5944_0_0j2
  · exact n5944_0_0j3
  · exact n5944_0_0j4
  · exact n5944_0_0j5
  · exact n5944_0_0j6
  · exact n5944_0_0j7
  · exact n5944_0_0j8
  · exact n5944_0_0j9
  · exact n5944_0_0j10
private theorem n5945_0_0j0 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t0
private theorem n5945_0_0j1 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t1
private theorem n5945_0_0j2 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t2
private theorem n5945_0_0j3 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t3
private theorem n5945_0_0j5 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t5
private theorem n5945_0_0j6 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5945_0_0v (fun _ => activeSpan129) n5945_0_0t6
private theorem n5945_0_0j7 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t7
private theorem n5945_0_0j8 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t8
private theorem n5945_0_0j9 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5945_0_0v (by simp) n5945_0_0t9
private theorem n5945_0_0j4 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5945_valid endpointValue5946_valid endpointPass5945_4
private theorem n5945_0_0j10 : SpanFeatureComponent (atomOwner ⟨5945,by decide⟩) 129 (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5945_valid endpointValue5946_valid endpointPass5945_10
theorem atomReplay5945 : Numerics.SpanFeatureBounds (atomOwner ⟨5945,by decide⟩) (atomSpan ⟨5945,by decide⟩) (atomLeft ⟨5945,by decide⟩) (atomRight ⟨5945,by decide⟩) := by
  have hs : atomSpan ⟨5945,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5945,by decide⟩ = (⟨3673259839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5945,by decide⟩ = (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5945_0_0j0
  · exact n5945_0_0j1
  · exact n5945_0_0j2
  · exact n5945_0_0j3
  · exact n5945_0_0j4
  · exact n5945_0_0j5
  · exact n5945_0_0j6
  · exact n5945_0_0j7
  · exact n5945_0_0j8
  · exact n5945_0_0j9
  · exact n5945_0_0j10
private theorem n5946_0_0j0 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t0
private theorem n5946_0_0j1 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t1
private theorem n5946_0_0j2 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t2
private theorem n5946_0_0j3 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t3
private theorem n5946_0_0j5 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t5
private theorem n5946_0_0j6 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5946_0_0v (fun _ => activeSpan129) n5946_0_0t6
private theorem n5946_0_0j7 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t7
private theorem n5946_0_0j8 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t8
private theorem n5946_0_0j9 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5946_0_0v (by simp) n5946_0_0t9
private theorem n5946_0_0j4 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5946_valid endpointValue5947_valid endpointPass5946_4
private theorem n5946_0_0j10 : SpanFeatureComponent (atomOwner ⟨5946,by decide⟩) 129 (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) (⟨3401257,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5946_valid endpointValue5947_valid endpointPass5946_10
theorem atomReplay5946 : Numerics.SpanFeatureBounds (atomOwner ⟨5946,by decide⟩) (atomSpan ⟨5946,by decide⟩) (atomLeft ⟨5946,by decide⟩) (atomRight ⟨5946,by decide⟩) := by
  have hs : atomSpan ⟨5946,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5946,by decide⟩ = (⟨29386469989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5946,by decide⟩ = (⟨3401257,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5946_0_0j0
  · exact n5946_0_0j1
  · exact n5946_0_0j2
  · exact n5946_0_0j3
  · exact n5946_0_0j4
  · exact n5946_0_0j5
  · exact n5946_0_0j6
  · exact n5946_0_0j7
  · exact n5946_0_0j8
  · exact n5946_0_0j9
  · exact n5946_0_0j10
private theorem n5947_0_0j0 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t0
private theorem n5947_0_0j1 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t1
private theorem n5947_0_0j2 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t2
private theorem n5947_0_0j3 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t3
private theorem n5947_0_0j5 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t5
private theorem n5947_0_0j6 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5947_0_0v (fun _ => activeSpan129) n5947_0_0t6
private theorem n5947_0_0j7 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t7
private theorem n5947_0_0j8 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t8
private theorem n5947_0_0j9 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5947_0_0v (by simp) n5947_0_0t9
private theorem n5947_0_0j4 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5947_valid endpointValue5948_valid endpointPass5947_4
private theorem n5947_0_0j10 : SpanFeatureComponent (atomOwner ⟨5947,by decide⟩) 129 (⟨3401257,5242880,by decide,by decide⟩ : ℚ) (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5947_valid endpointValue5948_valid endpointPass5947_10
theorem atomReplay5947 : Numerics.SpanFeatureBounds (atomOwner ⟨5947,by decide⟩) (atomSpan ⟨5947,by decide⟩) (atomLeft ⟨5947,by decide⟩) (atomRight ⟨5947,by decide⟩) := by
  have hs : atomSpan ⟨5947,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5947,by decide⟩ = (⟨3401257,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5947,by decide⟩ = (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5947_0_0j0
  · exact n5947_0_0j1
  · exact n5947_0_0j2
  · exact n5947_0_0j3
  · exact n5947_0_0j4
  · exact n5947_0_0j5
  · exact n5947_0_0j6
  · exact n5947_0_0j7
  · exact n5947_0_0j8
  · exact n5947_0_0j9
  · exact n5947_0_0j10
private theorem n5948_0_0j0 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t0
private theorem n5948_0_0j1 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t1
private theorem n5948_0_0j2 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t2
private theorem n5948_0_0j3 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t3
private theorem n5948_0_0j5 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t5
private theorem n5948_0_0j6 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5948_0_0v (fun _ => activeSpan129) n5948_0_0t6
private theorem n5948_0_0j7 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t7
private theorem n5948_0_0j8 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t8
private theorem n5948_0_0j9 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5948_0_0v (by simp) n5948_0_0t9
private theorem n5948_0_0j4 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5948_valid endpointValue5949_valid endpointPass5948_4
private theorem n5948_0_0j10 : SpanFeatureComponent (atomOwner ⟨5948,by decide⟩) 129 (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5948_valid endpointValue5949_valid endpointPass5948_10
theorem atomReplay5948 : Numerics.SpanFeatureBounds (atomOwner ⟨5948,by decide⟩) (atomSpan ⟨5948,by decide⟩) (atomLeft ⟨5948,by decide⟩) (atomRight ⟨5948,by decide⟩) := by
  have hs : atomSpan ⟨5948,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5948,by decide⟩ = (⟨29387250179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5948,by decide⟩ = (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5948_0_0j0
  · exact n5948_0_0j1
  · exact n5948_0_0j2
  · exact n5948_0_0j3
  · exact n5948_0_0j4
  · exact n5948_0_0j5
  · exact n5948_0_0j6
  · exact n5948_0_0j7
  · exact n5948_0_0j8
  · exact n5948_0_0j9
  · exact n5948_0_0j10
private theorem n5949_0_0j0 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t0
private theorem n5949_0_0j1 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t1
private theorem n5949_0_0j2 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t2
private theorem n5949_0_0j3 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t3
private theorem n5949_0_0j5 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t5
private theorem n5949_0_0j6 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5949_0_0v (fun _ => activeSpan129) n5949_0_0t6
private theorem n5949_0_0j7 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t7
private theorem n5949_0_0j8 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t8
private theorem n5949_0_0j9 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5949_0_0v (by simp) n5949_0_0t9
private theorem n5949_0_0j4 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5949_valid endpointValue5950_valid endpointPass5949_4
private theorem n5949_0_0j10 : SpanFeatureComponent (atomOwner ⟨5949,by decide⟩) 129 (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5949_valid endpointValue5950_valid endpointPass5949_10
theorem atomReplay5949 : Numerics.SpanFeatureBounds (atomOwner ⟨5949,by decide⟩) (atomSpan ⟨5949,by decide⟩) (atomLeft ⟨5949,by decide⟩) (atomRight ⟨5949,by decide⟩) := by
  have hs : atomSpan ⟨5949,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5949,by decide⟩ = (⟨734690977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5949,by decide⟩ = (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5949_0_0j0
  · exact n5949_0_0j1
  · exact n5949_0_0j2
  · exact n5949_0_0j3
  · exact n5949_0_0j4
  · exact n5949_0_0j5
  · exact n5949_0_0j6
  · exact n5949_0_0j7
  · exact n5949_0_0j8
  · exact n5949_0_0j9
  · exact n5949_0_0j10
private theorem n5950_0_0j0 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t0
private theorem n5950_0_0j1 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t1
private theorem n5950_0_0j2 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t2
private theorem n5950_0_0j3 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t3
private theorem n5950_0_0j5 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t5
private theorem n5950_0_0j6 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5950_0_0v (fun _ => activeSpan129) n5950_0_0t6
private theorem n5950_0_0j7 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t7
private theorem n5950_0_0j8 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t8
private theorem n5950_0_0j9 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5950_0_0v (by simp) n5950_0_0t9
private theorem n5950_0_0j4 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5950_valid endpointValue5951_valid endpointPass5950_4
private theorem n5950_0_0j10 : SpanFeatureComponent (atomOwner ⟨5950,by decide⟩) 129 (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) (⟨57399247,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5950_valid endpointValue5951_valid endpointPass5950_10
theorem atomReplay5950 : Numerics.SpanFeatureBounds (atomOwner ⟨5950,by decide⟩) (atomSpan ⟨5950,by decide⟩) (atomLeft ⟨5950,by decide⟩) (atomRight ⟨5950,by decide⟩) := by
  have hs : atomSpan ⟨5950,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5950,by decide⟩ = (⟨1088445451,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5950,by decide⟩ = (⟨57399247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5950_0_0j0
  · exact n5950_0_0j1
  · exact n5950_0_0j2
  · exact n5950_0_0j3
  · exact n5950_0_0j4
  · exact n5950_0_0j5
  · exact n5950_0_0j6
  · exact n5950_0_0j7
  · exact n5950_0_0j8
  · exact n5950_0_0j9
  · exact n5950_0_0j10
private theorem n5951_0_0j0 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t0
private theorem n5951_0_0j1 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t1
private theorem n5951_0_0j2 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t2
private theorem n5951_0_0j3 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t3
private theorem n5951_0_0j5 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t5
private theorem n5951_0_0j6 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5951_0_0v (fun _ => activeSpan129) n5951_0_0t6
private theorem n5951_0_0j7 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t7
private theorem n5951_0_0j8 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t8
private theorem n5951_0_0j9 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5951_0_0v (by simp) n5951_0_0t9
private theorem n5951_0_0j4 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5951_valid endpointValue5952_valid endpointPass5951_4
private theorem n5951_0_0j10 : SpanFeatureComponent (atomOwner ⟨5951,by decide⟩) 129 (⟨57399247,88473600,by decide,by decide⟩ : ℚ) (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5951_valid endpointValue5952_valid endpointPass5951_10
theorem atomReplay5951 : Numerics.SpanFeatureBounds (atomOwner ⟨5951,by decide⟩) (atomSpan ⟨5951,by decide⟩) (atomLeft ⟨5951,by decide⟩) (atomRight ⟨5951,by decide⟩) := by
  have hs : atomSpan ⟨5951,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5951,by decide⟩ = (⟨57399247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5951,by decide⟩ = (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5951_0_0j0
  · exact n5951_0_0j1
  · exact n5951_0_0j2
  · exact n5951_0_0j3
  · exact n5951_0_0j4
  · exact n5951_0_0j5
  · exact n5951_0_0j6
  · exact n5951_0_0j7
  · exact n5951_0_0j8
  · exact n5951_0_0j9
  · exact n5951_0_0j10

theorem replayPart185 : CoversIndices AtomReplayed 5920 5952 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5920 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5920
  · intro h
    exact atomReplay5921
  · intro h
    exact atomReplay5922
  · intro h
    exact atomReplay5923
  · intro h
    exact atomReplay5924
  · intro h
    exact atomReplay5925
  · intro h
    exact atomReplay5926
  · intro h
    exact atomReplay5927
  · intro h
    exact atomReplay5928
  · intro h
    exact atomReplay5929
  · intro h
    exact atomReplay5930
  · intro h
    exact atomReplay5931
  · intro h
    exact atomReplay5932
  · intro h
    exact atomReplay5933
  · intro h
    exact atomReplay5934
  · intro h
    exact atomReplay5935
  · intro h
    exact atomReplay5936
  · intro h
    exact atomReplay5937
  · intro h
    exact atomReplay5938
  · intro h
    exact atomReplay5939
  · intro h
    exact atomReplay5940
  · intro h
    exact atomReplay5941
  · intro h
    exact atomReplay5942
  · intro h
    exact atomReplay5943
  · intro h
    exact atomReplay5944
  · intro h
    exact atomReplay5945
  · intro h
    exact atomReplay5946
  · intro h
    exact atomReplay5947
  · intro h
    exact atomReplay5948
  · intro h
    exact atomReplay5949
  · intro h
    exact atomReplay5950
  · intro h
    exact atomReplay5951
end Frankl.CertificateFeature
