import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part153
import Frankl.CertificateFeatureReplay.Part151
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4896_0_0j0 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t0
private theorem n4896_0_0j1 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t1
private theorem n4896_0_0j2 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t2
private theorem n4896_0_0j3 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t3
private theorem n4896_0_0j5 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t5
private theorem n4896_0_0j6 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4896_0_0v (fun _ => activeSpan128) n4896_0_0t6
private theorem n4896_0_0j7 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t7
private theorem n4896_0_0j8 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t8
private theorem n4896_0_0j9 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4896_0_0v (by simp) n4896_0_0t9
private theorem n4896_0_0j4 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4896_valid endpointValue4897_valid endpointPass4896_4
private theorem n4896_0_0j10 : SpanFeatureComponent (atomOwner ⟨4896,by decide⟩) 128 (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) (⟨110609,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4896_valid endpointValue4897_valid endpointPass4896_10
theorem atomReplay4896 : Numerics.SpanFeatureBounds (atomOwner ⟨4896,by decide⟩) (atomSpan ⟨4896,by decide⟩) (atomLeft ⟨4896,by decide⟩) (atomRight ⟨4896,by decide⟩) := by
  have hs : atomSpan ⟨4896,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4896,by decide⟩ = (⟨3624402401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4896,by decide⟩ = (⟨110609,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4896_0_0j0
  · exact n4896_0_0j1
  · exact n4896_0_0j2
  · exact n4896_0_0j3
  · exact n4896_0_0j4
  · exact n4896_0_0j5
  · exact n4896_0_0j6
  · exact n4896_0_0j7
  · exact n4896_0_0j8
  · exact n4896_0_0j9
  · exact n4896_0_0j10
private theorem n4897_0_0j0 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t0
private theorem n4897_0_0j1 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t1
private theorem n4897_0_0j2 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t2
private theorem n4897_0_0j3 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t3
private theorem n4897_0_0j5 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t5
private theorem n4897_0_0j6 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4897_0_0v (fun _ => activeSpan128) n4897_0_0t6
private theorem n4897_0_0j7 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t7
private theorem n4897_0_0j8 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t8
private theorem n4897_0_0j9 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4897_0_0v (by simp) n4897_0_0t9
private theorem n4897_0_0j4 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4897_valid endpointValue4898_valid endpointPass4897_4
private theorem n4897_0_0j10 : SpanFeatureComponent (atomOwner ⟨4897,by decide⟩) 128 (⟨110609,172800,by decide,by decide⟩ : ℚ) (⟨134239629,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4897_valid endpointValue4898_valid endpointPass4897_10
theorem atomReplay4897 : Numerics.SpanFeatureBounds (atomOwner ⟨4897,by decide⟩) (atomSpan ⟨4897,by decide⟩) (atomLeft ⟨4897,by decide⟩) (atomRight ⟨4897,by decide⟩) := by
  have hs : atomSpan ⟨4897,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4897,by decide⟩ = (⟨110609,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4897,by decide⟩ = (⟨134239629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4897_0_0j0
  · exact n4897_0_0j1
  · exact n4897_0_0j2
  · exact n4897_0_0j3
  · exact n4897_0_0j4
  · exact n4897_0_0j5
  · exact n4897_0_0j6
  · exact n4897_0_0j7
  · exact n4897_0_0j8
  · exact n4897_0_0j9
  · exact n4897_0_0j10
private theorem n4898_0_0j0 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t0
private theorem n4898_0_0j1 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t1
private theorem n4898_0_0j2 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t2
private theorem n4898_0_0j3 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t3
private theorem n4898_0_0j5 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t5
private theorem n4898_0_0j6 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4898_0_0v (fun _ => activeSpan128) n4898_0_0t6
private theorem n4898_0_0j7 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t7
private theorem n4898_0_0j8 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t8
private theorem n4898_0_0j9 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4898_0_0v (by simp) n4898_0_0t9
private theorem n4898_0_0j4 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4898_valid endpointValue4899_valid endpointPass4898_4
private theorem n4898_0_0j10 : SpanFeatureComponent (atomOwner ⟨4898,by decide⟩) 128 (⟨134239629,209715200,by decide,by decide⟩ : ℚ) (⟨453063151,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4898_valid endpointValue4899_valid endpointPass4898_10
theorem atomReplay4898 : Numerics.SpanFeatureBounds (atomOwner ⟨4898,by decide⟩) (atomSpan ⟨4898,by decide⟩) (atomLeft ⟨4898,by decide⟩) (atomRight ⟨4898,by decide⟩) := by
  have hs : atomSpan ⟨4898,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4898,by decide⟩ = (⟨134239629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4898,by decide⟩ = (⟨453063151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4898_0_0j0
  · exact n4898_0_0j1
  · exact n4898_0_0j2
  · exact n4898_0_0j3
  · exact n4898_0_0j4
  · exact n4898_0_0j5
  · exact n4898_0_0j6
  · exact n4898_0_0j7
  · exact n4898_0_0j8
  · exact n4898_0_0j9
  · exact n4898_0_0j10
private theorem n4899_0_0j0 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t0
private theorem n4899_0_0j1 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t1
private theorem n4899_0_0j2 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t2
private theorem n4899_0_0j3 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t3
private theorem n4899_0_0j5 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t5
private theorem n4899_0_0j6 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4899_0_0v (fun _ => activeSpan128) n4899_0_0t6
private theorem n4899_0_0j7 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t7
private theorem n4899_0_0j8 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t8
private theorem n4899_0_0j9 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4899_0_0v (by simp) n4899_0_0t9
private theorem n4899_0_0j4 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4899_valid endpointValue4900_valid endpointPass4899_4
private theorem n4899_0_0j10 : SpanFeatureComponent (atomOwner ⟨4899,by decide⟩) 128 (⟨453063151,707788800,by decide,by decide⟩ : ℚ) (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4899_valid endpointValue4900_valid endpointPass4899_10
theorem atomReplay4899 : Numerics.SpanFeatureBounds (atomOwner ⟨4899,by decide⟩) (atomSpan ⟨4899,by decide⟩) (atomLeft ⟨4899,by decide⟩) (atomRight ⟨4899,by decide⟩) := by
  have hs : atomSpan ⟨4899,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4899,by decide⟩ = (⟨453063151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4899,by decide⟩ = (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4899_0_0j0
  · exact n4899_0_0j1
  · exact n4899_0_0j2
  · exact n4899_0_0j3
  · exact n4899_0_0j4
  · exact n4899_0_0j5
  · exact n4899_0_0j6
  · exact n4899_0_0j7
  · exact n4899_0_0j8
  · exact n4899_0_0j9
  · exact n4899_0_0j10
private theorem n4900_0_0j0 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t0
private theorem n4900_0_0j1 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t1
private theorem n4900_0_0j2 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t2
private theorem n4900_0_0j3 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t3
private theorem n4900_0_0j5 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t5
private theorem n4900_0_0j6 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4900_0_0v (fun _ => activeSpan128) n4900_0_0t6
private theorem n4900_0_0j7 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t7
private theorem n4900_0_0j8 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t8
private theorem n4900_0_0j9 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4900_0_0v (by simp) n4900_0_0t9
private theorem n4900_0_0j4 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4900_valid endpointValue4901_valid endpointPass4900_4
private theorem n4900_0_0j10 : SpanFeatureComponent (atomOwner ⟨4900,by decide⟩) 128 (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) (⟨2097557,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4900_valid endpointValue4901_valid endpointPass4900_10
theorem atomReplay4900 : Numerics.SpanFeatureBounds (atomOwner ⟨4900,by decide⟩) (atomSpan ⟨4900,by decide⟩) (atomLeft ⟨4900,by decide⟩) (atomRight ⟨4900,by decide⟩) := by
  have hs : atomSpan ⟨4900,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4900,by decide⟩ = (⟨3624541381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4900,by decide⟩ = (⟨2097557,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4900_0_0j0
  · exact n4900_0_0j1
  · exact n4900_0_0j2
  · exact n4900_0_0j3
  · exact n4900_0_0j4
  · exact n4900_0_0j5
  · exact n4900_0_0j6
  · exact n4900_0_0j7
  · exact n4900_0_0j8
  · exact n4900_0_0j9
  · exact n4900_0_0j10
private theorem n4901_0_0j0 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t0
private theorem n4901_0_0j1 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t1
private theorem n4901_0_0j2 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t2
private theorem n4901_0_0j3 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t3
private theorem n4901_0_0j5 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t5
private theorem n4901_0_0j6 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4901_0_0v (fun _ => activeSpan128) n4901_0_0t6
private theorem n4901_0_0j7 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t7
private theorem n4901_0_0j8 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t8
private theorem n4901_0_0j9 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4901_0_0v (by simp) n4901_0_0t9
private theorem n4901_0_0j4 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4901_valid endpointValue4902_valid endpointPass4901_4
private theorem n4901_0_0j10 : SpanFeatureComponent (atomOwner ⟨4901,by decide⟩) 128 (⟨2097557,3276800,by decide,by decide⟩ : ℚ) (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4901_valid endpointValue4902_valid endpointPass4901_10
theorem atomReplay4901 : Numerics.SpanFeatureBounds (atomOwner ⟨4901,by decide⟩) (atomSpan ⟨4901,by decide⟩) (atomLeft ⟨4901,by decide⟩) (atomRight ⟨4901,by decide⟩) := by
  have hs : atomSpan ⟨4901,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4901,by decide⟩ = (⟨2097557,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4901,by decide⟩ = (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4901_0_0j0
  · exact n4901_0_0j1
  · exact n4901_0_0j2
  · exact n4901_0_0j3
  · exact n4901_0_0j4
  · exact n4901_0_0j5
  · exact n4901_0_0j6
  · exact n4901_0_0j7
  · exact n4901_0_0j8
  · exact n4901_0_0j9
  · exact n4901_0_0j10
private theorem n4902_0_0j0 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t0
private theorem n4902_0_0j1 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t1
private theorem n4902_0_0j2 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t2
private theorem n4902_0_0j3 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t3
private theorem n4902_0_0j5 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t5
private theorem n4902_0_0j6 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4902_0_0v (fun _ => activeSpan128) n4902_0_0t6
private theorem n4902_0_0j7 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t7
private theorem n4902_0_0j8 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t8
private theorem n4902_0_0j9 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4902_0_0v (by simp) n4902_0_0t9
private theorem n4902_0_0j4 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4902_valid endpointValue4903_valid endpointPass4902_4
private theorem n4902_0_0j10 : SpanFeatureComponent (atomOwner ⟨4902,by decide⟩) 128 (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) (⟨453081941,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4902_valid endpointValue4903_valid endpointPass4902_10
theorem atomReplay4902 : Numerics.SpanFeatureBounds (atomOwner ⟨4902,by decide⟩) (atomSpan ⟨4902,by decide⟩) (atomLeft ⟨4902,by decide⟩) (atomRight ⟨4902,by decide⟩) := by
  have hs : atomSpan ⟨4902,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4902,by decide⟩ = (⟨3624616547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4902,by decide⟩ = (⟨453081941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4902_0_0j0
  · exact n4902_0_0j1
  · exact n4902_0_0j2
  · exact n4902_0_0j3
  · exact n4902_0_0j4
  · exact n4902_0_0j5
  · exact n4902_0_0j6
  · exact n4902_0_0j7
  · exact n4902_0_0j8
  · exact n4902_0_0j9
  · exact n4902_0_0j10
private theorem n4903_0_0j0 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t0
private theorem n4903_0_0j1 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t1
private theorem n4903_0_0j2 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t2
private theorem n4903_0_0j3 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t3
private theorem n4903_0_0j5 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t5
private theorem n4903_0_0j6 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4903_0_0v (fun _ => activeSpan128) n4903_0_0t6
private theorem n4903_0_0j7 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t7
private theorem n4903_0_0j8 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t8
private theorem n4903_0_0j9 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4903_0_0v (by simp) n4903_0_0t9
private theorem n4903_0_0j4 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4903_valid endpointValue4904_valid endpointPass4903_4
private theorem n4903_0_0j10 : SpanFeatureComponent (atomOwner ⟨4903,by decide⟩) 128 (⟨453081941,707788800,by decide,by decide⟩ : ℚ) (⟨134247979,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4903_valid endpointValue4904_valid endpointPass4903_10
theorem atomReplay4903 : Numerics.SpanFeatureBounds (atomOwner ⟨4903,by decide⟩) (atomSpan ⟨4903,by decide⟩) (atomLeft ⟨4903,by decide⟩) (atomRight ⟨4903,by decide⟩) := by
  have hs : atomSpan ⟨4903,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4903,by decide⟩ = (⟨453081941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4903,by decide⟩ = (⟨134247979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4903_0_0j0
  · exact n4903_0_0j1
  · exact n4903_0_0j2
  · exact n4903_0_0j3
  · exact n4903_0_0j4
  · exact n4903_0_0j5
  · exact n4903_0_0j6
  · exact n4903_0_0j7
  · exact n4903_0_0j8
  · exact n4903_0_0j9
  · exact n4903_0_0j10
private theorem n4904_0_0j0 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t0
private theorem n4904_0_0j1 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t1
private theorem n4904_0_0j2 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t2
private theorem n4904_0_0j3 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t3
private theorem n4904_0_0j5 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t5
private theorem n4904_0_0j6 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4904_0_0v (fun _ => activeSpan128) n4904_0_0t6
private theorem n4904_0_0j7 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t7
private theorem n4904_0_0j8 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t8
private theorem n4904_0_0j9 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4904_0_0v (by simp) n4904_0_0t9
private theorem n4904_0_0j4 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4904_valid endpointValue4905_valid endpointPass4904_4
private theorem n4904_0_0j10 : SpanFeatureComponent (atomOwner ⟨4904,by decide⟩) 128 (⟨134247979,209715200,by decide,by decide⟩ : ℚ) (⟨7079563,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4904_valid endpointValue4905_valid endpointPass4904_10
theorem atomReplay4904 : Numerics.SpanFeatureBounds (atomOwner ⟨4904,by decide⟩) (atomSpan ⟨4904,by decide⟩) (atomLeft ⟨4904,by decide⟩) (atomRight ⟨4904,by decide⟩) := by
  have hs : atomSpan ⟨4904,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4904,by decide⟩ = (⟨134247979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4904,by decide⟩ = (⟨7079563,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4904_0_0j0
  · exact n4904_0_0j1
  · exact n4904_0_0j2
  · exact n4904_0_0j3
  · exact n4904_0_0j4
  · exact n4904_0_0j5
  · exact n4904_0_0j6
  · exact n4904_0_0j7
  · exact n4904_0_0j8
  · exact n4904_0_0j9
  · exact n4904_0_0j10
private theorem n4905_0_0j0 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t0
private theorem n4905_0_0j1 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t1
private theorem n4905_0_0j2 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t2
private theorem n4905_0_0j3 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t3
private theorem n4905_0_0j5 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t5
private theorem n4905_0_0j6 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4905_0_0v (fun _ => activeSpan128) n4905_0_0t6
private theorem n4905_0_0j7 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t7
private theorem n4905_0_0j8 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t8
private theorem n4905_0_0j9 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4905_0_0v (by simp) n4905_0_0t9
private theorem n4905_0_0j4 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4905_valid endpointValue4906_valid endpointPass4905_4
private theorem n4905_0_0j10 : SpanFeatureComponent (atomOwner ⟨4905,by decide⟩) 128 (⟨7079563,11059200,by decide,by decide⟩ : ℚ) (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4905_valid endpointValue4906_valid endpointPass4905_10
theorem atomReplay4905 : Numerics.SpanFeatureBounds (atomOwner ⟨4905,by decide⟩) (atomSpan ⟨4905,by decide⟩) (atomLeft ⟨4905,by decide⟩) (atomRight ⟨4905,by decide⟩) := by
  have hs : atomSpan ⟨4905,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4905,by decide⟩ = (⟨7079563,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4905,by decide⟩ = (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4905_0_0j0
  · exact n4905_0_0j1
  · exact n4905_0_0j2
  · exact n4905_0_0j3
  · exact n4905_0_0j4
  · exact n4905_0_0j5
  · exact n4905_0_0j6
  · exact n4905_0_0j7
  · exact n4905_0_0j8
  · exact n4905_0_0j9
  · exact n4905_0_0j10
private theorem n4906_0_0j0 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t0
private theorem n4906_0_0j1 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t1
private theorem n4906_0_0j2 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t2
private theorem n4906_0_0j3 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t3
private theorem n4906_0_0j5 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t5
private theorem n4906_0_0j6 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4906_0_0v (fun _ => activeSpan128) n4906_0_0t6
private theorem n4906_0_0j7 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t7
private theorem n4906_0_0j8 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t8
private theorem n4906_0_0j9 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4906_0_0v (by simp) n4906_0_0t9
private theorem n4906_0_0j4 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4906_valid endpointValue4907_valid endpointPass4906_4
private theorem n4906_0_0j10 : SpanFeatureComponent (atomOwner ⟨4906,by decide⟩) 128 (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) (⟨16781577,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4906_valid endpointValue4907_valid endpointPass4906_10
theorem atomReplay4906 : Numerics.SpanFeatureBounds (atomOwner ⟨4906,by decide⟩) (atomSpan ⟨4906,by decide⟩) (atomLeft ⟨4906,by decide⟩) (atomRight ⟨4906,by decide⟩) := by
  have hs : atomSpan ⟨4906,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4906,by decide⟩ = (⟨3624777991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4906,by decide⟩ = (⟨16781577,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4906_0_0j0
  · exact n4906_0_0j1
  · exact n4906_0_0j2
  · exact n4906_0_0j3
  · exact n4906_0_0j4
  · exact n4906_0_0j5
  · exact n4906_0_0j6
  · exact n4906_0_0j7
  · exact n4906_0_0j8
  · exact n4906_0_0j9
  · exact n4906_0_0j10
private theorem n4907_0_0j0 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t0
private theorem n4907_0_0j1 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t1
private theorem n4907_0_0j2 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t2
private theorem n4907_0_0j3 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t3
private theorem n4907_0_0j5 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t5
private theorem n4907_0_0j6 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4907_0_0v (fun _ => activeSpan128) n4907_0_0t6
private theorem n4907_0_0j7 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t7
private theorem n4907_0_0j8 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t8
private theorem n4907_0_0j9 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4907_0_0v (by simp) n4907_0_0t9
private theorem n4907_0_0j4 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4907_valid endpointValue4908_valid endpointPass4907_4
private theorem n4907_0_0j10 : SpanFeatureComponent (atomOwner ⟨4907,by decide⟩) 128 (⟨16781577,26214400,by decide,by decide⟩ : ℚ) (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4907_valid endpointValue4908_valid endpointPass4907_10
theorem atomReplay4907 : Numerics.SpanFeatureBounds (atomOwner ⟨4907,by decide⟩) (atomSpan ⟨4907,by decide⟩) (atomLeft ⟨4907,by decide⟩) (atomRight ⟨4907,by decide⟩) := by
  have hs : atomSpan ⟨4907,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4907,by decide⟩ = (⟨16781577,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4907,by decide⟩ = (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4907_0_0j0
  · exact n4907_0_0j1
  · exact n4907_0_0j2
  · exact n4907_0_0j3
  · exact n4907_0_0j4
  · exact n4907_0_0j5
  · exact n4907_0_0j6
  · exact n4907_0_0j7
  · exact n4907_0_0j8
  · exact n4907_0_0j9
  · exact n4907_0_0j10
private theorem n4908_0_0j0 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t0
private theorem n4908_0_0j1 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t1
private theorem n4908_0_0j2 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t2
private theorem n4908_0_0j3 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t3
private theorem n4908_0_0j5 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t5
private theorem n4908_0_0j6 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4908_0_0v (fun _ => activeSpan128) n4908_0_0t6
private theorem n4908_0_0j7 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t7
private theorem n4908_0_0j8 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t8
private theorem n4908_0_0j9 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4908_0_0v (by simp) n4908_0_0t9
private theorem n4908_0_0j4 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4908_valid endpointValue4909_valid endpointPass4908_4
private theorem n4908_0_0j10 : SpanFeatureComponent (atomOwner ⟨4908,by decide⟩) 128 (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) (⟨56639197,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4908_valid endpointValue4909_valid endpointPass4908_10
theorem atomReplay4908 : Numerics.SpanFeatureBounds (atomOwner ⟨4908,by decide⟩) (atomSpan ⟨4908,by decide⟩) (atomLeft ⟨4908,by decide⟩) (atomRight ⟨4908,by decide⟩) := by
  have hs : atomSpan ⟨4908,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4908,by decide⟩ = (⟨3624864173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4908,by decide⟩ = (⟨56639197,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4908_0_0j0
  · exact n4908_0_0j1
  · exact n4908_0_0j2
  · exact n4908_0_0j3
  · exact n4908_0_0j4
  · exact n4908_0_0j5
  · exact n4908_0_0j6
  · exact n4908_0_0j7
  · exact n4908_0_0j8
  · exact n4908_0_0j9
  · exact n4908_0_0j10
private theorem n4909_0_0j0 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t0
private theorem n4909_0_0j1 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t1
private theorem n4909_0_0j2 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t2
private theorem n4909_0_0j3 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t3
private theorem n4909_0_0j5 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t5
private theorem n4909_0_0j6 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4909_0_0v (fun _ => activeSpan128) n4909_0_0t6
private theorem n4909_0_0j7 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t7
private theorem n4909_0_0j8 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t8
private theorem n4909_0_0j9 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4909_0_0v (by simp) n4909_0_0t9
private theorem n4909_0_0j4 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4909_valid endpointValue4910_valid endpointPass4909_4
private theorem n4909_0_0j10 : SpanFeatureComponent (atomOwner ⟨4909,by decide⟩) 128 (⟨56639197,88473600,by decide,by decide⟩ : ℚ) (⟨134257553,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4909_valid endpointValue4910_valid endpointPass4909_10
theorem atomReplay4909 : Numerics.SpanFeatureBounds (atomOwner ⟨4909,by decide⟩) (atomSpan ⟨4909,by decide⟩) (atomLeft ⟨4909,by decide⟩) (atomRight ⟨4909,by decide⟩) := by
  have hs : atomSpan ⟨4909,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4909,by decide⟩ = (⟨56639197,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4909,by decide⟩ = (⟨134257553,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4909_0_0j0
  · exact n4909_0_0j1
  · exact n4909_0_0j2
  · exact n4909_0_0j3
  · exact n4909_0_0j4
  · exact n4909_0_0j5
  · exact n4909_0_0j6
  · exact n4909_0_0j7
  · exact n4909_0_0j8
  · exact n4909_0_0j9
  · exact n4909_0_0j10
private theorem n4910_0_0j0 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t0
private theorem n4910_0_0j1 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t1
private theorem n4910_0_0j2 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t2
private theorem n4910_0_0j3 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t3
private theorem n4910_0_0j5 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t5
private theorem n4910_0_0j6 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4910_0_0v (fun _ => activeSpan128) n4910_0_0t6
private theorem n4910_0_0j7 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t7
private theorem n4910_0_0j8 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t8
private theorem n4910_0_0j9 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4910_0_0v (by simp) n4910_0_0t9
private theorem n4910_0_0j4 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4910_valid endpointValue4911_valid endpointPass4910_4
private theorem n4910_0_0j10 : SpanFeatureComponent (atomOwner ⟨4910,by decide⟩) 128 (⟨134257553,209715200,by decide,by decide⟩ : ℚ) (⟨453125017,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4910_valid endpointValue4911_valid endpointPass4910_10
theorem atomReplay4910 : Numerics.SpanFeatureBounds (atomOwner ⟨4910,by decide⟩) (atomSpan ⟨4910,by decide⟩) (atomLeft ⟨4910,by decide⟩) (atomRight ⟨4910,by decide⟩) := by
  have hs : atomSpan ⟨4910,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4910,by decide⟩ = (⟨134257553,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4910,by decide⟩ = (⟨453125017,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4910_0_0j0
  · exact n4910_0_0j1
  · exact n4910_0_0j2
  · exact n4910_0_0j3
  · exact n4910_0_0j4
  · exact n4910_0_0j5
  · exact n4910_0_0j6
  · exact n4910_0_0j7
  · exact n4910_0_0j8
  · exact n4910_0_0j9
  · exact n4910_0_0j10
private theorem n4911_0_0j0 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t0
private theorem n4911_0_0j1 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t1
private theorem n4911_0_0j2 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t2
private theorem n4911_0_0j3 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t3
private theorem n4911_0_0j5 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t5
private theorem n4911_0_0j6 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4911_0_0v (fun _ => activeSpan128) n4911_0_0t6
private theorem n4911_0_0j7 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t7
private theorem n4911_0_0j8 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t8
private theorem n4911_0_0j9 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4911_0_0v (by simp) n4911_0_0t9
private theorem n4911_0_0j4 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4911_valid endpointValue4912_valid endpointPass4911_4
private theorem n4911_0_0j10 : SpanFeatureComponent (atomOwner ⟨4911,by decide⟩) 128 (⟨453125017,707788800,by decide,by decide⟩ : ℚ) (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4911_valid endpointValue4912_valid endpointPass4911_10
theorem atomReplay4911 : Numerics.SpanFeatureBounds (atomOwner ⟨4911,by decide⟩) (atomSpan ⟨4911,by decide⟩) (atomLeft ⟨4911,by decide⟩) (atomRight ⟨4911,by decide⟩) := by
  have hs : atomSpan ⟨4911,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4911,by decide⟩ = (⟨453125017,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4911,by decide⟩ = (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4911_0_0j0
  · exact n4911_0_0j1
  · exact n4911_0_0j2
  · exact n4911_0_0j3
  · exact n4911_0_0j4
  · exact n4911_0_0j5
  · exact n4911_0_0j6
  · exact n4911_0_0j7
  · exact n4911_0_0j8
  · exact n4911_0_0j9
  · exact n4911_0_0j10
private theorem n4912_0_0j0 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t0
private theorem n4912_0_0j1 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t1
private theorem n4912_0_0j2 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t2
private theorem n4912_0_0j3 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t3
private theorem n4912_0_0j5 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t5
private theorem n4912_0_0j6 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4912_0_0v (fun _ => activeSpan128) n4912_0_0t6
private theorem n4912_0_0j7 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t7
private theorem n4912_0_0j8 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t8
private theorem n4912_0_0j9 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4912_0_0v (by simp) n4912_0_0t9
private theorem n4912_0_0j4 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4912_valid endpointValue4913_valid endpointPass4912_4
private theorem n4912_0_0j10 : SpanFeatureComponent (atomOwner ⟨4912,by decide⟩) 128 (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) (⟨32779,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4912_valid endpointValue4913_valid endpointPass4912_10
theorem atomReplay4912 : Numerics.SpanFeatureBounds (atomOwner ⟨4912,by decide⟩) (atomSpan ⟨4912,by decide⟩) (atomLeft ⟨4912,by decide⟩) (atomRight ⟨4912,by decide⟩) := by
  have hs : atomSpan ⟨4912,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4912,by decide⟩ = (⟨3625047217,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4912,by decide⟩ = (⟨32779,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4912_0_0j0
  · exact n4912_0_0j1
  · exact n4912_0_0j2
  · exact n4912_0_0j3
  · exact n4912_0_0j4
  · exact n4912_0_0j5
  · exact n4912_0_0j6
  · exact n4912_0_0j7
  · exact n4912_0_0j8
  · exact n4912_0_0j9
  · exact n4912_0_0j10
private theorem n4913_0_0j0 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t0
private theorem n4913_0_0j1 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t1
private theorem n4913_0_0j2 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t2
private theorem n4913_0_0j3 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t3
private theorem n4913_0_0j5 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t5
private theorem n4913_0_0j6 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4913_0_0v (fun _ => activeSpan128) n4913_0_0t6
private theorem n4913_0_0j7 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t7
private theorem n4913_0_0j8 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t8
private theorem n4913_0_0j9 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4913_0_0v (by simp) n4913_0_0t9
private theorem n4913_0_0j4 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4913_valid endpointValue4914_valid endpointPass4913_4
private theorem n4913_0_0j10 : SpanFeatureComponent (atomOwner ⟨4913,by decide⟩) 128 (⟨32779,51200,by decide,by decide⟩ : ℚ) (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4913_valid endpointValue4914_valid endpointPass4913_10
theorem atomReplay4913 : Numerics.SpanFeatureBounds (atomOwner ⟨4913,by decide⟩) (atomSpan ⟨4913,by decide⟩) (atomLeft ⟨4913,by decide⟩) (atomRight ⟨4913,by decide⟩) := by
  have hs : atomSpan ⟨4913,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4913,by decide⟩ = (⟨32779,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4913,by decide⟩ = (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4913_0_0j0
  · exact n4913_0_0j1
  · exact n4913_0_0j2
  · exact n4913_0_0j3
  · exact n4913_0_0j4
  · exact n4913_0_0j5
  · exact n4913_0_0j6
  · exact n4913_0_0j7
  · exact n4913_0_0j8
  · exact n4913_0_0j9
  · exact n4913_0_0j10
private theorem n4914_0_0j0 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t0
private theorem n4914_0_0j1 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t1
private theorem n4914_0_0j2 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t2
private theorem n4914_0_0j3 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t3
private theorem n4914_0_0j5 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t5
private theorem n4914_0_0j6 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4914_0_0v (fun _ => activeSpan128) n4914_0_0t6
private theorem n4914_0_0j7 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t7
private theorem n4914_0_0j8 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t8
private theorem n4914_0_0j9 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4914_0_0v (by simp) n4914_0_0t9
private theorem n4914_0_0j4 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4914_valid endpointValue4915_valid endpointPass4914_4
private theorem n4914_0_0j10 : SpanFeatureComponent (atomOwner ⟨4914,by decide⟩) 128 (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) (⟨453149207,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4914_valid endpointValue4915_valid endpointPass4914_10
theorem atomReplay4914 : Numerics.SpanFeatureBounds (atomOwner ⟨4914,by decide⟩) (atomSpan ⟨4914,by decide⟩) (atomLeft ⟨4914,by decide⟩) (atomRight ⟨4914,by decide⟩) := by
  have hs : atomSpan ⟨4914,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4914,by decide⟩ = (⟨3625143983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4914,by decide⟩ = (⟨453149207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4914_0_0j0
  · exact n4914_0_0j1
  · exact n4914_0_0j2
  · exact n4914_0_0j3
  · exact n4914_0_0j4
  · exact n4914_0_0j5
  · exact n4914_0_0j6
  · exact n4914_0_0j7
  · exact n4914_0_0j8
  · exact n4914_0_0j9
  · exact n4914_0_0j10
private theorem n4915_0_0j0 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t0
private theorem n4915_0_0j1 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t1
private theorem n4915_0_0j2 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t2
private theorem n4915_0_0j3 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t3
private theorem n4915_0_0j5 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t5
private theorem n4915_0_0j6 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4915_0_0v (fun _ => activeSpan128) n4915_0_0t6
private theorem n4915_0_0j7 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t7
private theorem n4915_0_0j8 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t8
private theorem n4915_0_0j9 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4915_0_0v (by simp) n4915_0_0t9
private theorem n4915_0_0j4 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4915_valid endpointValue4916_valid endpointPass4915_4
private theorem n4915_0_0j10 : SpanFeatureComponent (atomOwner ⟨4915,by decide⟩) 128 (⟨453149207,707788800,by decide,by decide⟩ : ℚ) (⟨134268303,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4915_valid endpointValue4916_valid endpointPass4915_10
theorem atomReplay4915 : Numerics.SpanFeatureBounds (atomOwner ⟨4915,by decide⟩) (atomSpan ⟨4915,by decide⟩) (atomLeft ⟨4915,by decide⟩) (atomRight ⟨4915,by decide⟩) := by
  have hs : atomSpan ⟨4915,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4915,by decide⟩ = (⟨453149207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4915,by decide⟩ = (⟨134268303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4915_0_0j0
  · exact n4915_0_0j1
  · exact n4915_0_0j2
  · exact n4915_0_0j3
  · exact n4915_0_0j4
  · exact n4915_0_0j5
  · exact n4915_0_0j6
  · exact n4915_0_0j7
  · exact n4915_0_0j8
  · exact n4915_0_0j9
  · exact n4915_0_0j10
private theorem n4916_0_0j0 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t0
private theorem n4916_0_0j1 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t1
private theorem n4916_0_0j2 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t2
private theorem n4916_0_0j3 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t3
private theorem n4916_0_0j5 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t5
private theorem n4916_0_0j6 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4916_0_0v (fun _ => activeSpan128) n4916_0_0t6
private theorem n4916_0_0j7 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t7
private theorem n4916_0_0j8 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t8
private theorem n4916_0_0j9 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4916_0_0v (by simp) n4916_0_0t9
private theorem n4916_0_0j4 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4916_valid endpointValue4917_valid endpointPass4916_4
private theorem n4916_0_0j10 : SpanFeatureComponent (atomOwner ⟨4916,by decide⟩) 128 (⟨134268303,209715200,by decide,by decide⟩ : ℚ) (⟨56645243,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4916_valid endpointValue4917_valid endpointPass4916_10
theorem atomReplay4916 : Numerics.SpanFeatureBounds (atomOwner ⟨4916,by decide⟩) (atomSpan ⟨4916,by decide⟩) (atomLeft ⟨4916,by decide⟩) (atomRight ⟨4916,by decide⟩) := by
  have hs : atomSpan ⟨4916,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4916,by decide⟩ = (⟨134268303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4916,by decide⟩ = (⟨56645243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4916_0_0j0
  · exact n4916_0_0j1
  · exact n4916_0_0j2
  · exact n4916_0_0j3
  · exact n4916_0_0j4
  · exact n4916_0_0j5
  · exact n4916_0_0j6
  · exact n4916_0_0j7
  · exact n4916_0_0j8
  · exact n4916_0_0j9
  · exact n4916_0_0j10
private theorem n4917_0_0j0 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t0
private theorem n4917_0_0j1 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t1
private theorem n4917_0_0j2 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t2
private theorem n4917_0_0j3 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t3
private theorem n4917_0_0j5 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t5
private theorem n4917_0_0j6 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4917_0_0v (fun _ => activeSpan128) n4917_0_0t6
private theorem n4917_0_0j7 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t7
private theorem n4917_0_0j8 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t8
private theorem n4917_0_0j9 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4917_0_0v (by simp) n4917_0_0t9
private theorem n4917_0_0j4 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4917_valid endpointValue4918_valid endpointPass4917_4
private theorem n4917_0_0j10 : SpanFeatureComponent (atomOwner ⟨4917,by decide⟩) 128 (⟨56645243,88473600,by decide,by decide⟩ : ℚ) (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4917_valid endpointValue4918_valid endpointPass4917_10
theorem atomReplay4917 : Numerics.SpanFeatureBounds (atomOwner ⟨4917,by decide⟩) (atomSpan ⟨4917,by decide⟩) (atomLeft ⟨4917,by decide⟩) (atomRight ⟨4917,by decide⟩) := by
  have hs : atomSpan ⟨4917,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4917,by decide⟩ = (⟨56645243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4917,by decide⟩ = (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4917_0_0j0
  · exact n4917_0_0j1
  · exact n4917_0_0j2
  · exact n4917_0_0j3
  · exact n4917_0_0j4
  · exact n4917_0_0j5
  · exact n4917_0_0j6
  · exact n4917_0_0j7
  · exact n4917_0_0j8
  · exact n4917_0_0j9
  · exact n4917_0_0j10
private theorem n4918_0_0j0 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t0
private theorem n4918_0_0j1 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t1
private theorem n4918_0_0j2 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t2
private theorem n4918_0_0j3 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t3
private theorem n4918_0_0j5 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t5
private theorem n4918_0_0j6 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4918_0_0v (fun _ => activeSpan128) n4918_0_0t6
private theorem n4918_0_0j7 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t7
private theorem n4918_0_0j8 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t8
private theorem n4918_0_0j9 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4918_0_0v (by simp) n4918_0_0t9
private theorem n4918_0_0j4 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4918_valid endpointValue4919_valid endpointPass4918_4
private theorem n4918_0_0j10 : SpanFeatureComponent (atomOwner ⟨4918,by decide⟩) 128 (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) (⟨16784263,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4918_valid endpointValue4919_valid endpointPass4918_10
theorem atomReplay4918 : Numerics.SpanFeatureBounds (atomOwner ⟨4918,by decide⟩) (atomSpan ⟨4918,by decide⟩) (atomLeft ⟨4918,by decide⟩) (atomRight ⟨4918,by decide⟩) := by
  have hs : atomSpan ⟨4918,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4918,by decide⟩ = (⟨3625347763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4918,by decide⟩ = (⟨16784263,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4918_0_0j0
  · exact n4918_0_0j1
  · exact n4918_0_0j2
  · exact n4918_0_0j3
  · exact n4918_0_0j4
  · exact n4918_0_0j5
  · exact n4918_0_0j6
  · exact n4918_0_0j7
  · exact n4918_0_0j8
  · exact n4918_0_0j9
  · exact n4918_0_0j10
private theorem n4919_0_0j0 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t0
private theorem n4919_0_0j1 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t1
private theorem n4919_0_0j2 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t2
private theorem n4919_0_0j3 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t3
private theorem n4919_0_0j5 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t5
private theorem n4919_0_0j6 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4919_0_0v (fun _ => activeSpan128) n4919_0_0t6
private theorem n4919_0_0j7 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t7
private theorem n4919_0_0j8 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t8
private theorem n4919_0_0j9 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4919_0_0v (by simp) n4919_0_0t9
private theorem n4919_0_0j4 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4919_valid endpointValue4920_valid endpointPass4919_4
private theorem n4919_0_0j10 : SpanFeatureComponent (atomOwner ⟨4919,by decide⟩) 128 (⟨16784263,26214400,by decide,by decide⟩ : ℚ) (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4919_valid endpointValue4920_valid endpointPass4919_10
theorem atomReplay4919 : Numerics.SpanFeatureBounds (atomOwner ⟨4919,by decide⟩) (atomSpan ⟨4919,by decide⟩) (atomLeft ⟨4919,by decide⟩) (atomRight ⟨4919,by decide⟩) := by
  have hs : atomSpan ⟨4919,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4919,by decide⟩ = (⟨16784263,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4919,by decide⟩ = (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4919_0_0j0
  · exact n4919_0_0j1
  · exact n4919_0_0j2
  · exact n4919_0_0j3
  · exact n4919_0_0j4
  · exact n4919_0_0j5
  · exact n4919_0_0j6
  · exact n4919_0_0j7
  · exact n4919_0_0j8
  · exact n4919_0_0j9
  · exact n4919_0_0j10
private theorem n4920_0_0j0 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t0
private theorem n4920_0_0j1 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t1
private theorem n4920_0_0j2 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t2
private theorem n4920_0_0j3 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t3
private theorem n4920_0_0j5 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t5
private theorem n4920_0_0j6 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4920_0_0v (fun _ => activeSpan128) n4920_0_0t6
private theorem n4920_0_0j7 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t7
private theorem n4920_0_0j8 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t8
private theorem n4920_0_0j9 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4920_0_0v (by simp) n4920_0_0t9
private theorem n4920_0_0j4 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4920_valid endpointValue4921_valid endpointPass4920_4
private theorem n4920_0_0j10 : SpanFeatureComponent (atomOwner ⟨4920,by decide⟩) 128 (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) (⟨7081073,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4920_valid endpointValue4921_valid endpointPass4920_10
theorem atomReplay4920 : Numerics.SpanFeatureBounds (atomOwner ⟨4920,by decide⟩) (atomSpan ⟨4920,by decide⟩) (atomLeft ⟨4920,by decide⟩) (atomRight ⟨4920,by decide⟩) := by
  have hs : atomSpan ⟨4920,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4920,by decide⟩ = (⟨3625454681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4920,by decide⟩ = (⟨7081073,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4920_0_0j0
  · exact n4920_0_0j1
  · exact n4920_0_0j2
  · exact n4920_0_0j3
  · exact n4920_0_0j4
  · exact n4920_0_0j5
  · exact n4920_0_0j6
  · exact n4920_0_0j7
  · exact n4920_0_0j8
  · exact n4920_0_0j9
  · exact n4920_0_0j10
private theorem n4921_0_0j0 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t0
private theorem n4921_0_0j1 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t1
private theorem n4921_0_0j2 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t2
private theorem n4921_0_0j3 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t3
private theorem n4921_0_0j5 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t5
private theorem n4921_0_0j6 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4921_0_0v (fun _ => activeSpan128) n4921_0_0t6
private theorem n4921_0_0j7 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t7
private theorem n4921_0_0j8 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t8
private theorem n4921_0_0j9 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4921_0_0v (by simp) n4921_0_0t9
private theorem n4921_0_0j4 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4921_valid endpointValue4922_valid endpointPass4921_4
private theorem n4921_0_0j10 : SpanFeatureComponent (atomOwner ⟨4921,by decide⟩) 128 (⟨7081073,11059200,by decide,by decide⟩ : ℚ) (⟨134280181,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4921_valid endpointValue4922_valid endpointPass4921_10
theorem atomReplay4921 : Numerics.SpanFeatureBounds (atomOwner ⟨4921,by decide⟩) (atomSpan ⟨4921,by decide⟩) (atomLeft ⟨4921,by decide⟩) (atomRight ⟨4921,by decide⟩) := by
  have hs : atomSpan ⟨4921,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4921,by decide⟩ = (⟨7081073,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4921,by decide⟩ = (⟨134280181,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4921_0_0j0
  · exact n4921_0_0j1
  · exact n4921_0_0j2
  · exact n4921_0_0j3
  · exact n4921_0_0j4
  · exact n4921_0_0j5
  · exact n4921_0_0j6
  · exact n4921_0_0j7
  · exact n4921_0_0j8
  · exact n4921_0_0j9
  · exact n4921_0_0j10
private theorem n4922_0_0j0 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t0
private theorem n4922_0_0j1 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t1
private theorem n4922_0_0j2 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t2
private theorem n4922_0_0j3 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t3
private theorem n4922_0_0j5 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t5
private theorem n4922_0_0j6 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4922_0_0v (fun _ => activeSpan128) n4922_0_0t6
private theorem n4922_0_0j7 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t7
private theorem n4922_0_0j8 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t8
private theorem n4922_0_0j9 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4922_0_0v (by simp) n4922_0_0t9
private theorem n4922_0_0j4 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4922_valid endpointValue4923_valid endpointPass4922_4
private theorem n4922_0_0j10 : SpanFeatureComponent (atomOwner ⟨4922,by decide⟩) 128 (⟨134280181,209715200,by decide,by decide⟩ : ℚ) (⟨453202651,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4922_valid endpointValue4923_valid endpointPass4922_10
theorem atomReplay4922 : Numerics.SpanFeatureBounds (atomOwner ⟨4922,by decide⟩) (atomSpan ⟨4922,by decide⟩) (atomLeft ⟨4922,by decide⟩) (atomRight ⟨4922,by decide⟩) := by
  have hs : atomSpan ⟨4922,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4922,by decide⟩ = (⟨134280181,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4922,by decide⟩ = (⟨453202651,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4922_0_0j0
  · exact n4922_0_0j1
  · exact n4922_0_0j2
  · exact n4922_0_0j3
  · exact n4922_0_0j4
  · exact n4922_0_0j5
  · exact n4922_0_0j6
  · exact n4922_0_0j7
  · exact n4922_0_0j8
  · exact n4922_0_0j9
  · exact n4922_0_0j10
private theorem n4923_0_0j0 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t0
private theorem n4923_0_0j1 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t1
private theorem n4923_0_0j2 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t2
private theorem n4923_0_0j3 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t3
private theorem n4923_0_0j5 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t5
private theorem n4923_0_0j6 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4923_0_0v (fun _ => activeSpan128) n4923_0_0t6
private theorem n4923_0_0j7 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t7
private theorem n4923_0_0j8 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t8
private theorem n4923_0_0j9 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4923_0_0v (by simp) n4923_0_0t9
private theorem n4923_0_0j4 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4923_valid endpointValue4924_valid endpointPass4923_4
private theorem n4923_0_0j10 : SpanFeatureComponent (atomOwner ⟨4923,by decide⟩) 128 (⟨453202651,707788800,by decide,by decide⟩ : ℚ) (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4923_valid endpointValue4924_valid endpointPass4923_10
theorem atomReplay4923 : Numerics.SpanFeatureBounds (atomOwner ⟨4923,by decide⟩) (atomSpan ⟨4923,by decide⟩) (atomLeft ⟨4923,by decide⟩) (atomRight ⟨4923,by decide⟩) := by
  have hs : atomSpan ⟨4923,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4923,by decide⟩ = (⟨453202651,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4923,by decide⟩ = (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4923_0_0j0
  · exact n4923_0_0j1
  · exact n4923_0_0j2
  · exact n4923_0_0j3
  · exact n4923_0_0j4
  · exact n4923_0_0j5
  · exact n4923_0_0j6
  · exact n4923_0_0j7
  · exact n4923_0_0j8
  · exact n4923_0_0j9
  · exact n4923_0_0j10
private theorem n4924_0_0j0 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t0
private theorem n4924_0_0j1 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t1
private theorem n4924_0_0j2 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t2
private theorem n4924_0_0j3 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t3
private theorem n4924_0_0j5 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t5
private theorem n4924_0_0j6 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4924_0_0v (fun _ => activeSpan128) n4924_0_0t6
private theorem n4924_0_0j7 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t7
private theorem n4924_0_0j8 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t8
private theorem n4924_0_0j9 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4924_0_0v (by simp) n4924_0_0t9
private theorem n4924_0_0j4 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4924_valid endpointValue4925_valid endpointPass4924_4
private theorem n4924_0_0j10 : SpanFeatureComponent (atomOwner ⟨4924,by decide⟩) 128 (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4924_valid endpointValue4925_valid endpointPass4924_10
theorem atomReplay4924 : Numerics.SpanFeatureBounds (atomOwner ⟨4924,by decide⟩) (atomSpan ⟨4924,by decide⟩) (atomLeft ⟨4924,by decide⟩) (atomRight ⟨4924,by decide⟩) := by
  have hs : atomSpan ⟨4924,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4924,by decide⟩ = (⟨1074266569,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4924,by decide⟩ = (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4924_0_0j0
  · exact n4924_0_0j1
  · exact n4924_0_0j2
  · exact n4924_0_0j3
  · exact n4924_0_0j4
  · exact n4924_0_0j5
  · exact n4924_0_0j6
  · exact n4924_0_0j7
  · exact n4924_0_0j8
  · exact n4924_0_0j9
  · exact n4924_0_0j10
private theorem n4925_0_0j0 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t0
private theorem n4925_0_0j1 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t1
private theorem n4925_0_0j2 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t2
private theorem n4925_0_0j3 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t3
private theorem n4925_0_0j5 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t5
private theorem n4925_0_0j6 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4925_0_0v (fun _ => activeSpan128) n4925_0_0t6
private theorem n4925_0_0j7 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t7
private theorem n4925_0_0j8 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t8
private theorem n4925_0_0j9 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4925_0_0v (by simp) n4925_0_0t9
private theorem n4925_0_0j4 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4925_valid endpointValue4926_valid endpointPass4925_4
private theorem n4925_0_0j10 : SpanFeatureComponent (atomOwner ⟨4925,by decide⟩) 128 (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4925_valid endpointValue4926_valid endpointPass4925_10
theorem atomReplay4925 : Numerics.SpanFeatureBounds (atomOwner ⟨4925,by decide⟩) (atomSpan ⟨4925,by decide⟩) (atomLeft ⟨4925,by decide⟩) (atomRight ⟨4925,by decide⟩) := by
  have hs : atomSpan ⟨4925,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4925,by decide⟩ = (⟨3625678333,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4925,by decide⟩ = (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4925_0_0j0
  · exact n4925_0_0j1
  · exact n4925_0_0j2
  · exact n4925_0_0j3
  · exact n4925_0_0j4
  · exact n4925_0_0j5
  · exact n4925_0_0j6
  · exact n4925_0_0j7
  · exact n4925_0_0j8
  · exact n4925_0_0j9
  · exact n4925_0_0j10
private theorem n4926_0_0j0 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t0
private theorem n4926_0_0j1 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t1
private theorem n4926_0_0j2 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t2
private theorem n4926_0_0j3 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t3
private theorem n4926_0_0j5 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t5
private theorem n4926_0_0j6 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4926_0_0v (fun _ => activeSpan128) n4926_0_0t6
private theorem n4926_0_0j7 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t7
private theorem n4926_0_0j8 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t8
private theorem n4926_0_0j9 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4926_0_0v (by simp) n4926_0_0t9
private theorem n4926_0_0j4 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4926_valid endpointValue4927_valid endpointPass4926_4
private theorem n4926_0_0j10 : SpanFeatureComponent (atomOwner ⟨4926,by decide⟩) 128 (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) (⟨2098227,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4926_valid endpointValue4927_valid endpointPass4926_10
theorem atomReplay4926 : Numerics.SpanFeatureBounds (atomOwner ⟨4926,by decide⟩) (atomSpan ⟨4926,by decide⟩) (atomLeft ⟨4926,by decide⟩) (atomRight ⟨4926,by decide⟩) := by
  have hs : atomSpan ⟨4926,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4926,by decide⟩ = (⟨29005657561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4926,by decide⟩ = (⟨2098227,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4926_0_0j0
  · exact n4926_0_0j1
  · exact n4926_0_0j2
  · exact n4926_0_0j3
  · exact n4926_0_0j4
  · exact n4926_0_0j5
  · exact n4926_0_0j6
  · exact n4926_0_0j7
  · exact n4926_0_0j8
  · exact n4926_0_0j9
  · exact n4926_0_0j10
private theorem n4927_0_0j0 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t0
private theorem n4927_0_0j1 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t1
private theorem n4927_0_0j2 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t2
private theorem n4927_0_0j3 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t3
private theorem n4927_0_0j5 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t5
private theorem n4927_0_0j6 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4927_0_0v (fun _ => activeSpan128) n4927_0_0t6
private theorem n4927_0_0j7 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t7
private theorem n4927_0_0j8 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t8
private theorem n4927_0_0j9 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4927_0_0v (by simp) n4927_0_0t9
private theorem n4927_0_0j4 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4927_valid endpointValue4928_valid endpointPass4927_4
private theorem n4927_0_0j10 : SpanFeatureComponent (atomOwner ⟨4927,by decide⟩) 128 (⟨2098227,3276800,by decide,by decide⟩ : ℚ) (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4927_valid endpointValue4928_valid endpointPass4927_10
theorem atomReplay4927 : Numerics.SpanFeatureBounds (atomOwner ⟨4927,by decide⟩) (atomSpan ⟨4927,by decide⟩) (atomLeft ⟨4927,by decide⟩) (atomRight ⟨4927,by decide⟩) := by
  have hs : atomSpan ⟨4927,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4927,by decide⟩ = (⟨2098227,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4927,by decide⟩ = (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4927_0_0j0
  · exact n4927_0_0j1
  · exact n4927_0_0j2
  · exact n4927_0_0j3
  · exact n4927_0_0j4
  · exact n4927_0_0j5
  · exact n4927_0_0j6
  · exact n4927_0_0j7
  · exact n4927_0_0j8
  · exact n4927_0_0j9
  · exact n4927_0_0j10

theorem replayPart153 : CoversIndices AtomReplayed 4896 4928 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4896 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4896
  · intro h
    exact atomReplay4897
  · intro h
    exact atomReplay4898
  · intro h
    exact atomReplay4899
  · intro h
    exact atomReplay4900
  · intro h
    exact atomReplay4901
  · intro h
    exact atomReplay4902
  · intro h
    exact atomReplay4903
  · intro h
    exact atomReplay4904
  · intro h
    exact atomReplay4905
  · intro h
    exact atomReplay4906
  · intro h
    exact atomReplay4907
  · intro h
    exact atomReplay4908
  · intro h
    exact atomReplay4909
  · intro h
    exact atomReplay4910
  · intro h
    exact atomReplay4911
  · intro h
    exact atomReplay4912
  · intro h
    exact atomReplay4913
  · intro h
    exact atomReplay4914
  · intro h
    exact atomReplay4915
  · intro h
    exact atomReplay4916
  · intro h
    exact atomReplay4917
  · intro h
    exact atomReplay4918
  · intro h
    exact atomReplay4919
  · intro h
    exact atomReplay4920
  · intro h
    exact atomReplay4921
  · intro h
    exact atomReplay4922
  · intro h
    exact atomReplay4923
  · intro h
    exact atomReplay4924
  · intro h
    exact atomReplay4925
  · intro h
    exact atomReplay4926
  · intro h
    exact atomReplay4927
end Frankl.CertificateFeature
