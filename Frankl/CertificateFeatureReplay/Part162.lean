import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part162
import Frankl.CertificateFeatureReplay.Part160
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5184_0_0j0 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t0
private theorem n5184_0_0j1 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t1
private theorem n5184_0_0j2 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t2
private theorem n5184_0_0j3 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t3
private theorem n5184_0_0j5 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t5
private theorem n5184_0_0j6 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5184_0_0v (fun _ => activeSpan128) n5184_0_0t6
private theorem n5184_0_0j7 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t7
private theorem n5184_0_0j8 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t8
private theorem n5184_0_0j9 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5184_0_0v (by simp) n5184_0_0t9
private theorem n5184_0_0j4 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5184_valid endpointValue5185_valid endpointPass5184_4
private theorem n5184_0_0j10 : SpanFeatureComponent (atomOwner ⟨5184,by decide⟩) 128 (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) (⟨134729729,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5184_valid endpointValue5185_valid endpointPass5184_10
theorem atomReplay5184 : Numerics.SpanFeatureBounds (atomOwner ⟨5184,by decide⟩) (atomSpan ⟨5184,by decide⟩) (atomLeft ⟨5184,by decide⟩) (atomRight ⟨5184,by decide⟩) := by
  have hs : atomSpan ⟨5184,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5184,by decide⟩ = (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5184,by decide⟩ = (⟨134729729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5184_0_0j0
  · exact n5184_0_0j1
  · exact n5184_0_0j2
  · exact n5184_0_0j3
  · exact n5184_0_0j4
  · exact n5184_0_0j5
  · exact n5184_0_0j6
  · exact n5184_0_0j7
  · exact n5184_0_0j8
  · exact n5184_0_0j9
  · exact n5184_0_0j10
private theorem n5185_0_0j0 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t0
private theorem n5185_0_0j1 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t1
private theorem n5185_0_0j2 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t2
private theorem n5185_0_0j3 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t3
private theorem n5185_0_0j5 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t5
private theorem n5185_0_0j6 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5185_0_0v (fun _ => activeSpan128) n5185_0_0t6
private theorem n5185_0_0j7 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t7
private theorem n5185_0_0j8 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t8
private theorem n5185_0_0j9 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5185_0_0v (by simp) n5185_0_0t9
private theorem n5185_0_0j4 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5185_valid endpointValue5186_valid endpointPass5185_4
private theorem n5185_0_0j10 : SpanFeatureComponent (atomOwner ⟨5185,by decide⟩) 128 (⟨134729729,209715200,by decide,by decide⟩ : ℚ) (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5185_valid endpointValue5186_valid endpointPass5185_10
theorem atomReplay5185 : Numerics.SpanFeatureBounds (atomOwner ⟨5185,by decide⟩) (atomSpan ⟨5185,by decide⟩) (atomLeft ⟨5185,by decide⟩) (atomRight ⟨5185,by decide⟩) := by
  have hs : atomSpan ⟨5185,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5185,by decide⟩ = (⟨134729729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5185,by decide⟩ = (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5185_0_0j0
  · exact n5185_0_0j1
  · exact n5185_0_0j2
  · exact n5185_0_0j3
  · exact n5185_0_0j4
  · exact n5185_0_0j5
  · exact n5185_0_0j6
  · exact n5185_0_0j7
  · exact n5185_0_0j8
  · exact n5185_0_0j9
  · exact n5185_0_0j10
private theorem n5186_0_0j0 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t0
private theorem n5186_0_0j1 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t1
private theorem n5186_0_0j2 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t2
private theorem n5186_0_0j3 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t3
private theorem n5186_0_0j5 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t5
private theorem n5186_0_0j6 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5186_0_0v (fun _ => activeSpan128) n5186_0_0t6
private theorem n5186_0_0j7 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t7
private theorem n5186_0_0j8 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t8
private theorem n5186_0_0j9 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5186_0_0v (by simp) n5186_0_0t9
private theorem n5186_0_0j4 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5186_valid endpointValue5187_valid endpointPass5186_4
private theorem n5186_0_0j10 : SpanFeatureComponent (atomOwner ⟨5186,by decide⟩) 128 (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) (⟨454726657,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5186_valid endpointValue5187_valid endpointPass5186_10
theorem atomReplay5186 : Numerics.SpanFeatureBounds (atomOwner ⟨5186,by decide⟩) (atomSpan ⟨5186,by decide⟩) (atomLeft ⟨5186,by decide⟩) (atomRight ⟨5186,by decide⟩) := by
  have hs : atomSpan ⟨5186,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5186,by decide⟩ = (⟨29102063741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5186,by decide⟩ = (⟨454726657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5186_0_0j0
  · exact n5186_0_0j1
  · exact n5186_0_0j2
  · exact n5186_0_0j3
  · exact n5186_0_0j4
  · exact n5186_0_0j5
  · exact n5186_0_0j6
  · exact n5186_0_0j7
  · exact n5186_0_0j8
  · exact n5186_0_0j9
  · exact n5186_0_0j10
private theorem n5187_0_0j0 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t0
private theorem n5187_0_0j1 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t1
private theorem n5187_0_0j2 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t2
private theorem n5187_0_0j3 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t3
private theorem n5187_0_0j5 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t5
private theorem n5187_0_0j6 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5187_0_0v (fun _ => activeSpan128) n5187_0_0t6
private theorem n5187_0_0j7 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t7
private theorem n5187_0_0j8 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t8
private theorem n5187_0_0j9 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5187_0_0v (by simp) n5187_0_0t9
private theorem n5187_0_0j4 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5187_valid endpointValue5188_valid endpointPass5187_4
private theorem n5187_0_0j10 : SpanFeatureComponent (atomOwner ⟨5187,by decide⟩) 128 (⟨454726657,707788800,by decide,by decide⟩ : ℚ) (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5187_valid endpointValue5188_valid endpointPass5187_10
theorem atomReplay5187 : Numerics.SpanFeatureBounds (atomOwner ⟨5187,by decide⟩) (atomSpan ⟨5187,by decide⟩) (atomLeft ⟨5187,by decide⟩) (atomRight ⟨5187,by decide⟩) := by
  have hs : atomSpan ⟨5187,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5187,by decide⟩ = (⟨454726657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5187,by decide⟩ = (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5187_0_0j0
  · exact n5187_0_0j1
  · exact n5187_0_0j2
  · exact n5187_0_0j3
  · exact n5187_0_0j4
  · exact n5187_0_0j5
  · exact n5187_0_0j6
  · exact n5187_0_0j7
  · exact n5187_0_0j8
  · exact n5187_0_0j9
  · exact n5187_0_0j10
private theorem n5188_0_0j0 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t0
private theorem n5188_0_0j1 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t1
private theorem n5188_0_0j2 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t2
private theorem n5188_0_0j3 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t3
private theorem n5188_0_0j5 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t5
private theorem n5188_0_0j6 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5188_0_0v (fun _ => activeSpan128) n5188_0_0t6
private theorem n5188_0_0j7 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t7
private theorem n5188_0_0j8 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t8
private theorem n5188_0_0j9 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5188_0_0v (by simp) n5188_0_0t9
private theorem n5188_0_0j4 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5188_valid endpointValue5189_valid endpointPass5188_4
private theorem n5188_0_0j10 : SpanFeatureComponent (atomOwner ⟨5188,by decide⟩) 128 (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5188_valid endpointValue5189_valid endpointPass5188_10
theorem atomReplay5188 : Numerics.SpanFeatureBounds (atomOwner ⟨5188,by decide⟩) (atomSpan ⟨5188,by decide⟩) (atomLeft ⟨5188,by decide⟩) (atomRight ⟨5188,by decide⟩) := by
  have hs : atomSpan ⟨5188,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5188,by decide⟩ = (⟨1077886977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5188,by decide⟩ = (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5188_0_0j0
  · exact n5188_0_0j1
  · exact n5188_0_0j2
  · exact n5188_0_0j3
  · exact n5188_0_0j4
  · exact n5188_0_0j5
  · exact n5188_0_0j6
  · exact n5188_0_0j7
  · exact n5188_0_0j8
  · exact n5188_0_0j9
  · exact n5188_0_0j10
private theorem n5189_0_0j0 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t0
private theorem n5189_0_0j1 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t1
private theorem n5189_0_0j2 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t2
private theorem n5189_0_0j3 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t3
private theorem n5189_0_0j5 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t5
private theorem n5189_0_0j6 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5189_0_0v (fun _ => activeSpan128) n5189_0_0t6
private theorem n5189_0_0j7 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t7
private theorem n5189_0_0j8 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t8
private theorem n5189_0_0j9 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5189_0_0v (by simp) n5189_0_0t9
private theorem n5189_0_0j4 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5189_valid endpointValue5190_valid endpointPass5189_4
private theorem n5189_0_0j10 : SpanFeatureComponent (atomOwner ⟨5189,by decide⟩) 128 (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5189_valid endpointValue5190_valid endpointPass5189_10
theorem atomReplay5189 : Numerics.SpanFeatureBounds (atomOwner ⟨5189,by decide⟩) (atomSpan ⟨5189,by decide⟩) (atomLeft ⟨5189,by decide⟩) (atomRight ⟨5189,by decide⟩) := by
  have hs : atomSpan ⟨5189,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5189,by decide⟩ = (⟨3637923841,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5189,by decide⟩ = (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5189_0_0j0
  · exact n5189_0_0j1
  · exact n5189_0_0j2
  · exact n5189_0_0j3
  · exact n5189_0_0j4
  · exact n5189_0_0j5
  · exact n5189_0_0j6
  · exact n5189_0_0j7
  · exact n5189_0_0j8
  · exact n5189_0_0j9
  · exact n5189_0_0j10
private theorem n5190_0_0j0 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t0
private theorem n5190_0_0j1 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t1
private theorem n5190_0_0j2 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t2
private theorem n5190_0_0j3 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t3
private theorem n5190_0_0j5 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t5
private theorem n5190_0_0j6 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5190_0_0v (fun _ => activeSpan128) n5190_0_0t6
private theorem n5190_0_0j7 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t7
private theorem n5190_0_0j8 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t8
private theorem n5190_0_0j9 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5190_0_0v (by simp) n5190_0_0t9
private theorem n5190_0_0j4 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5190_valid endpointValue5191_valid endpointPass5190_4
private theorem n5190_0_0j10 : SpanFeatureComponent (atomOwner ⟨5190,by decide⟩) 128 (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) (⟨257,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5190_valid endpointValue5191_valid endpointPass5190_10
theorem atomReplay5190 : Numerics.SpanFeatureBounds (atomOwner ⟨5190,by decide⟩) (atomSpan ⟨5190,by decide⟩) (atomLeft ⟨5190,by decide⟩) (atomRight ⟨5190,by decide⟩) := by
  have hs : atomSpan ⟨5190,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5190,by decide⟩ = (⟨29103833089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5190,by decide⟩ = (⟨257,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5190_0_0j0
  · exact n5190_0_0j1
  · exact n5190_0_0j2
  · exact n5190_0_0j3
  · exact n5190_0_0j4
  · exact n5190_0_0j5
  · exact n5190_0_0j6
  · exact n5190_0_0j7
  · exact n5190_0_0j8
  · exact n5190_0_0j9
  · exact n5190_0_0j10
private theorem n5191_0_0j0 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t0
private theorem n5191_0_0j1 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t1
private theorem n5191_0_0j2 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t2
private theorem n5191_0_0j3 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t3
private theorem n5191_0_0j5 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t5
private theorem n5191_0_0j6 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5191_0_0v (fun _ => activeSpan128) n5191_0_0t6
private theorem n5191_0_0j7 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t7
private theorem n5191_0_0j8 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t8
private theorem n5191_0_0j9 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5191_0_0v (by simp) n5191_0_0t9
private theorem n5191_0_0j4 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5191_valid endpointValue5192_valid endpointPass5191_4
private theorem n5191_0_0j10 : SpanFeatureComponent (atomOwner ⟨5191,by decide⟩) 128 (⟨257,400,by decide,by decide⟩ : ℚ) (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5191_valid endpointValue5192_valid endpointPass5191_10
theorem atomReplay5191 : Numerics.SpanFeatureBounds (atomOwner ⟨5191,by decide⟩) (atomSpan ⟨5191,by decide⟩) (atomLeft ⟨5191,by decide⟩) (atomRight ⟨5191,by decide⟩) := by
  have hs : atomSpan ⟨5191,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5191,by decide⟩ = (⟨257,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5191,by decide⟩ = (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5191_0_0j0
  · exact n5191_0_0j1
  · exact n5191_0_0j2
  · exact n5191_0_0j3
  · exact n5191_0_0j4
  · exact n5191_0_0j5
  · exact n5191_0_0j6
  · exact n5191_0_0j7
  · exact n5191_0_0j8
  · exact n5191_0_0j9
  · exact n5191_0_0j10
private theorem n5192_0_0j0 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t0
private theorem n5192_0_0j1 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t1
private theorem n5192_0_0j2 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t2
private theorem n5192_0_0j3 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t3
private theorem n5192_0_0j5 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t5
private theorem n5192_0_0j6 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5192_0_0v (fun _ => activeSpan128) n5192_0_0t6
private theorem n5192_0_0j7 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t7
private theorem n5192_0_0j8 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t8
private theorem n5192_0_0j9 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5192_0_0v (by simp) n5192_0_0t9
private theorem n5192_0_0j4 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5192_valid endpointValue5193_valid endpointPass5192_4
private theorem n5192_0_0j10 : SpanFeatureComponent (atomOwner ⟨5192,by decide⟩) 128 (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5192_valid endpointValue5193_valid endpointPass5192_10
theorem atomReplay5192 : Numerics.SpanFeatureBounds (atomOwner ⟨5192,by decide⟩) (atomSpan ⟨5192,by decide⟩) (atomLeft ⟨5192,by decide⟩) (atomRight ⟨5192,by decide⟩) := by
  have hs : atomSpan ⟨5192,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5192,by decide⟩ = (⟨29104717823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5192,by decide⟩ = (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5192_0_0j0
  · exact n5192_0_0j1
  · exact n5192_0_0j2
  · exact n5192_0_0j3
  · exact n5192_0_0j4
  · exact n5192_0_0j5
  · exact n5192_0_0j6
  · exact n5192_0_0j7
  · exact n5192_0_0j8
  · exact n5192_0_0j9
  · exact n5192_0_0j10
private theorem n5193_0_0j0 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t0
private theorem n5193_0_0j1 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t1
private theorem n5193_0_0j2 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t2
private theorem n5193_0_0j3 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t3
private theorem n5193_0_0j5 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t5
private theorem n5193_0_0j6 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5193_0_0v (fun _ => activeSpan128) n5193_0_0t6
private theorem n5193_0_0j7 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t7
private theorem n5193_0_0j8 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t8
private theorem n5193_0_0j9 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5193_0_0v (by simp) n5193_0_0t9
private theorem n5193_0_0j4 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5193_valid endpointValue5194_valid endpointPass5193_4
private theorem n5193_0_0j10 : SpanFeatureComponent (atomOwner ⟨5193,by decide⟩) 128 (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5193_valid endpointValue5194_valid endpointPass5193_10
theorem atomReplay5193 : Numerics.SpanFeatureBounds (atomOwner ⟨5193,by decide⟩) (atomSpan ⟨5193,by decide⟩) (atomLeft ⟨5193,by decide⟩) (atomRight ⟨5193,by decide⟩) := by
  have hs : atomSpan ⟨5193,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5193,by decide⟩ = (⟨3638145023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5193,by decide⟩ = (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5193_0_0j0
  · exact n5193_0_0j1
  · exact n5193_0_0j2
  · exact n5193_0_0j3
  · exact n5193_0_0j4
  · exact n5193_0_0j5
  · exact n5193_0_0j6
  · exact n5193_0_0j7
  · exact n5193_0_0j8
  · exact n5193_0_0j9
  · exact n5193_0_0j10
private theorem n5194_0_0j0 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t0
private theorem n5194_0_0j1 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t1
private theorem n5194_0_0j2 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t2
private theorem n5194_0_0j3 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t3
private theorem n5194_0_0j5 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t5
private theorem n5194_0_0j6 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5194_0_0v (fun _ => activeSpan128) n5194_0_0t6
private theorem n5194_0_0j7 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t7
private theorem n5194_0_0j8 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t8
private theorem n5194_0_0j9 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5194_0_0v (by simp) n5194_0_0t9
private theorem n5194_0_0j4 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5194_valid endpointValue5195_valid endpointPass5194_4
private theorem n5194_0_0j10 : SpanFeatureComponent (atomOwner ⟨5194,by decide⟩) 128 (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) (⟨454781951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5194_valid endpointValue5195_valid endpointPass5194_10
theorem atomReplay5194 : Numerics.SpanFeatureBounds (atomOwner ⟨5194,by decide⟩) (atomSpan ⟨5194,by decide⟩) (atomLeft ⟨5194,by decide⟩) (atomRight ⟨5194,by decide⟩) := by
  have hs : atomSpan ⟨5194,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5194,by decide⟩ = (⟨1077985279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5194,by decide⟩ = (⟨454781951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5194_0_0j0
  · exact n5194_0_0j1
  · exact n5194_0_0j2
  · exact n5194_0_0j3
  · exact n5194_0_0j4
  · exact n5194_0_0j5
  · exact n5194_0_0j6
  · exact n5194_0_0j7
  · exact n5194_0_0j8
  · exact n5194_0_0j9
  · exact n5194_0_0j10
private theorem n5195_0_0j0 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t0
private theorem n5195_0_0j1 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t1
private theorem n5195_0_0j2 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t2
private theorem n5195_0_0j3 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t3
private theorem n5195_0_0j5 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t5
private theorem n5195_0_0j6 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5195_0_0v (fun _ => activeSpan128) n5195_0_0t6
private theorem n5195_0_0j7 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t7
private theorem n5195_0_0j8 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t8
private theorem n5195_0_0j9 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5195_0_0v (by simp) n5195_0_0t9
private theorem n5195_0_0j4 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5195_valid endpointValue5196_valid endpointPass5195_4
private theorem n5195_0_0j10 : SpanFeatureComponent (atomOwner ⟨5195,by decide⟩) 128 (⟨454781951,707788800,by decide,by decide⟩ : ℚ) (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5195_valid endpointValue5196_valid endpointPass5195_10
theorem atomReplay5195 : Numerics.SpanFeatureBounds (atomOwner ⟨5195,by decide⟩) (atomSpan ⟨5195,by decide⟩) (atomLeft ⟨5195,by decide⟩) (atomRight ⟨5195,by decide⟩) := by
  have hs : atomSpan ⟨5195,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5195,by decide⟩ = (⟨454781951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5195,by decide⟩ = (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5195_0_0j0
  · exact n5195_0_0j1
  · exact n5195_0_0j2
  · exact n5195_0_0j3
  · exact n5195_0_0j4
  · exact n5195_0_0j5
  · exact n5195_0_0j6
  · exact n5195_0_0j7
  · exact n5195_0_0j8
  · exact n5195_0_0j9
  · exact n5195_0_0j10
private theorem n5196_0_0j0 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t0
private theorem n5196_0_0j1 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t1
private theorem n5196_0_0j2 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t2
private theorem n5196_0_0j3 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t3
private theorem n5196_0_0j5 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t5
private theorem n5196_0_0j6 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5196_0_0v (fun _ => activeSpan128) n5196_0_0t6
private theorem n5196_0_0j7 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t7
private theorem n5196_0_0j8 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t8
private theorem n5196_0_0j9 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5196_0_0v (by simp) n5196_0_0t9
private theorem n5196_0_0j4 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5196_valid endpointValue5197_valid endpointPass5196_4
private theorem n5196_0_0j10 : SpanFeatureComponent (atomOwner ⟨5196,by decide⟩) 128 (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) (⟨134754303,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5196_valid endpointValue5197_valid endpointPass5196_10
theorem atomReplay5196 : Numerics.SpanFeatureBounds (atomOwner ⟨5196,by decide⟩) (atomSpan ⟨5196,by decide⟩) (atomLeft ⟨5196,by decide⟩) (atomRight ⟨5196,by decide⟩) := by
  have hs : atomSpan ⟨5196,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5196,by decide⟩ = (⟨29106487171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5196,by decide⟩ = (⟨134754303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5196_0_0j0
  · exact n5196_0_0j1
  · exact n5196_0_0j2
  · exact n5196_0_0j3
  · exact n5196_0_0j4
  · exact n5196_0_0j5
  · exact n5196_0_0j6
  · exact n5196_0_0j7
  · exact n5196_0_0j8
  · exact n5196_0_0j9
  · exact n5196_0_0j10
private theorem n5197_0_0j0 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t0
private theorem n5197_0_0j1 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t1
private theorem n5197_0_0j2 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t2
private theorem n5197_0_0j3 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t3
private theorem n5197_0_0j5 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t5
private theorem n5197_0_0j6 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5197_0_0v (fun _ => activeSpan128) n5197_0_0t6
private theorem n5197_0_0j7 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t7
private theorem n5197_0_0j8 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t8
private theorem n5197_0_0j9 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5197_0_0v (by simp) n5197_0_0t9
private theorem n5197_0_0j4 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5197_valid endpointValue5198_valid endpointPass5197_4
private theorem n5197_0_0j10 : SpanFeatureComponent (atomOwner ⟨5197,by decide⟩) 128 (⟨134754303,209715200,by decide,by decide⟩ : ℚ) (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5197_valid endpointValue5198_valid endpointPass5197_10
theorem atomReplay5197 : Numerics.SpanFeatureBounds (atomOwner ⟨5197,by decide⟩) (atomSpan ⟨5197,by decide⟩) (atomLeft ⟨5197,by decide⟩) (atomRight ⟨5197,by decide⟩) := by
  have hs : atomSpan ⟨5197,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5197,by decide⟩ = (⟨134754303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5197,by decide⟩ = (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5197_0_0j0
  · exact n5197_0_0j1
  · exact n5197_0_0j2
  · exact n5197_0_0j3
  · exact n5197_0_0j4
  · exact n5197_0_0j5
  · exact n5197_0_0j6
  · exact n5197_0_0j7
  · exact n5197_0_0j8
  · exact n5197_0_0j9
  · exact n5197_0_0j10
private theorem n5198_0_0j0 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t0
private theorem n5198_0_0j1 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t1
private theorem n5198_0_0j2 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t2
private theorem n5198_0_0j3 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t3
private theorem n5198_0_0j5 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t5
private theorem n5198_0_0j6 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5198_0_0v (fun _ => activeSpan128) n5198_0_0t6
private theorem n5198_0_0j7 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t7
private theorem n5198_0_0j8 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t8
private theorem n5198_0_0j9 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5198_0_0v (by simp) n5198_0_0t9
private theorem n5198_0_0j4 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5198_valid endpointValue5199_valid endpointPass5198_4
private theorem n5198_0_0j10 : SpanFeatureComponent (atomOwner ⟨5198,by decide⟩) 128 (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) (⟨56851199,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5198_valid endpointValue5199_valid endpointPass5198_10
theorem atomReplay5198 : Numerics.SpanFeatureBounds (atomOwner ⟨5198,by decide⟩) (atomSpan ⟨5198,by decide⟩) (atomLeft ⟨5198,by decide⟩) (atomRight ⟨5198,by decide⟩) := by
  have hs : atomSpan ⟨5198,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5198,by decide⟩ = (⟨29107371689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5198,by decide⟩ = (⟨56851199,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5198_0_0j0
  · exact n5198_0_0j1
  · exact n5198_0_0j2
  · exact n5198_0_0j3
  · exact n5198_0_0j4
  · exact n5198_0_0j5
  · exact n5198_0_0j6
  · exact n5198_0_0j7
  · exact n5198_0_0j8
  · exact n5198_0_0j9
  · exact n5198_0_0j10
private theorem n5199_0_0j0 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t0
private theorem n5199_0_0j1 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t1
private theorem n5199_0_0j2 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t2
private theorem n5199_0_0j3 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t3
private theorem n5199_0_0j5 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t5
private theorem n5199_0_0j6 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5199_0_0v (fun _ => activeSpan128) n5199_0_0t6
private theorem n5199_0_0j7 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t7
private theorem n5199_0_0j8 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t8
private theorem n5199_0_0j9 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5199_0_0v (by simp) n5199_0_0t9
private theorem n5199_0_0j4 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5199_valid endpointValue5200_valid endpointPass5199_4
private theorem n5199_0_0j10 : SpanFeatureComponent (atomOwner ⟨5199,by decide⟩) 128 (⟨56851199,88473600,by decide,by decide⟩ : ℚ) (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5199_valid endpointValue5200_valid endpointPass5199_10
theorem atomReplay5199 : Numerics.SpanFeatureBounds (atomOwner ⟨5199,by decide⟩) (atomSpan ⟨5199,by decide⟩) (atomLeft ⟨5199,by decide⟩) (atomRight ⟨5199,by decide⟩) := by
  have hs : atomSpan ⟨5199,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5199,by decide⟩ = (⟨56851199,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5199,by decide⟩ = (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5199_0_0j0
  · exact n5199_0_0j1
  · exact n5199_0_0j2
  · exact n5199_0_0j3
  · exact n5199_0_0j4
  · exact n5199_0_0j5
  · exact n5199_0_0j6
  · exact n5199_0_0j7
  · exact n5199_0_0j8
  · exact n5199_0_0j9
  · exact n5199_0_0j10
private theorem n5200_0_0j0 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t0
private theorem n5200_0_0j1 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t1
private theorem n5200_0_0j2 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t2
private theorem n5200_0_0j3 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t3
private theorem n5200_0_0j5 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t5
private theorem n5200_0_0j6 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5200_0_0v (fun _ => activeSpan128) n5200_0_0t6
private theorem n5200_0_0j7 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t7
private theorem n5200_0_0j8 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t8
private theorem n5200_0_0j9 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5200_0_0v (by simp) n5200_0_0t9
private theorem n5200_0_0j4 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5200_valid endpointValue5201_valid endpointPass5200_4
private theorem n5200_0_0j10 : SpanFeatureComponent (atomOwner ⟨5200,by decide⟩) 128 (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5200_valid endpointValue5201_valid endpointPass5200_10
theorem atomReplay5200 : Numerics.SpanFeatureBounds (atomOwner ⟨5200,by decide⟩) (atomSpan ⟨5200,by decide⟩) (atomLeft ⟨5200,by decide⟩) (atomRight ⟨5200,by decide⟩) := by
  have hs : atomSpan ⟨5200,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5200,by decide⟩ = (⟨1078083557,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5200,by decide⟩ = (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5200_0_0j0
  · exact n5200_0_0j1
  · exact n5200_0_0j2
  · exact n5200_0_0j3
  · exact n5200_0_0j4
  · exact n5200_0_0j5
  · exact n5200_0_0j6
  · exact n5200_0_0j7
  · exact n5200_0_0j8
  · exact n5200_0_0j9
  · exact n5200_0_0j10
private theorem n5201_0_0j0 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t0
private theorem n5201_0_0j1 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t1
private theorem n5201_0_0j2 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t2
private theorem n5201_0_0j3 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t3
private theorem n5201_0_0j5 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t5
private theorem n5201_0_0j6 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5201_0_0v (fun _ => activeSpan128) n5201_0_0t6
private theorem n5201_0_0j7 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t7
private theorem n5201_0_0j8 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t8
private theorem n5201_0_0j9 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5201_0_0v (by simp) n5201_0_0t9
private theorem n5201_0_0j4 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5201_valid endpointValue5202_valid endpointPass5201_4
private theorem n5201_0_0j10 : SpanFeatureComponent (atomOwner ⟨5201,by decide⟩) 128 (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5201_valid endpointValue5202_valid endpointPass5201_10
theorem atomReplay5201 : Numerics.SpanFeatureBounds (atomOwner ⟨5201,by decide⟩) (atomSpan ⟨5201,by decide⟩) (atomLeft ⟨5201,by decide⟩) (atomRight ⟨5201,by decide⟩) := by
  have hs : atomSpan ⟨5201,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5201,by decide⟩ = (⟨3638587267,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5201,by decide⟩ = (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5201_0_0j0
  · exact n5201_0_0j1
  · exact n5201_0_0j2
  · exact n5201_0_0j3
  · exact n5201_0_0j4
  · exact n5201_0_0j5
  · exact n5201_0_0j6
  · exact n5201_0_0j7
  · exact n5201_0_0j8
  · exact n5201_0_0j9
  · exact n5201_0_0j10
private theorem n5202_0_0j0 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t0
private theorem n5202_0_0j1 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t1
private theorem n5202_0_0j2 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t2
private theorem n5202_0_0j3 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t3
private theorem n5202_0_0j5 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t5
private theorem n5202_0_0j6 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5202_0_0v (fun _ => activeSpan128) n5202_0_0t6
private theorem n5202_0_0j7 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t7
private theorem n5202_0_0j8 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t8
private theorem n5202_0_0j9 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5202_0_0v (by simp) n5202_0_0t9
private theorem n5202_0_0j4 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5202_valid endpointValue5203_valid endpointPass5202_4
private theorem n5202_0_0j10 : SpanFeatureComponent (atomOwner ⟨5202,by decide⟩) 128 (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) (⟨16845823,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5202_valid endpointValue5203_valid endpointPass5202_10
theorem atomReplay5202 : Numerics.SpanFeatureBounds (atomOwner ⟨5202,by decide⟩) (atomSpan ⟨5202,by decide⟩) (atomLeft ⟨5202,by decide⟩) (atomRight ⟨5202,by decide⟩) := by
  have hs : atomSpan ⟨5202,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5202,by decide⟩ = (⟨29109140173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5202,by decide⟩ = (⟨16845823,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5202_0_0j0
  · exact n5202_0_0j1
  · exact n5202_0_0j2
  · exact n5202_0_0j3
  · exact n5202_0_0j4
  · exact n5202_0_0j5
  · exact n5202_0_0j6
  · exact n5202_0_0j7
  · exact n5202_0_0j8
  · exact n5202_0_0j9
  · exact n5202_0_0j10
private theorem n5203_0_0j0 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t0
private theorem n5203_0_0j1 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t1
private theorem n5203_0_0j2 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t2
private theorem n5203_0_0j3 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t3
private theorem n5203_0_0j5 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t5
private theorem n5203_0_0j6 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5203_0_0v (fun _ => activeSpan128) n5203_0_0t6
private theorem n5203_0_0j7 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t7
private theorem n5203_0_0j8 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t8
private theorem n5203_0_0j9 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5203_0_0v (by simp) n5203_0_0t9
private theorem n5203_0_0j4 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5203_valid endpointValue5204_valid endpointPass5203_4
private theorem n5203_0_0j10 : SpanFeatureComponent (atomOwner ⟨5203,by decide⟩) 128 (⟨16845823,26214400,by decide,by decide⟩ : ℚ) (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5203_valid endpointValue5204_valid endpointPass5203_10
theorem atomReplay5203 : Numerics.SpanFeatureBounds (atomOwner ⟨5203,by decide⟩) (atomSpan ⟨5203,by decide⟩) (atomLeft ⟨5203,by decide⟩) (atomRight ⟨5203,by decide⟩) := by
  have hs : atomSpan ⟨5203,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5203,by decide⟩ = (⟨16845823,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5203,by decide⟩ = (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5203_0_0j0
  · exact n5203_0_0j1
  · exact n5203_0_0j2
  · exact n5203_0_0j3
  · exact n5203_0_0j4
  · exact n5203_0_0j5
  · exact n5203_0_0j6
  · exact n5203_0_0j7
  · exact n5203_0_0j8
  · exact n5203_0_0j9
  · exact n5203_0_0j10
private theorem n5204_0_0j0 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t0
private theorem n5204_0_0j1 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t1
private theorem n5204_0_0j2 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t2
private theorem n5204_0_0j3 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t3
private theorem n5204_0_0j5 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t5
private theorem n5204_0_0j6 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5204_0_0v (fun _ => activeSpan128) n5204_0_0t6
private theorem n5204_0_0j7 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t7
private theorem n5204_0_0j8 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t8
private theorem n5204_0_0j9 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5204_0_0v (by simp) n5204_0_0t9
private theorem n5204_0_0j4 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5204_valid endpointValue5205_valid endpointPass5204_4
private theorem n5204_0_0j10 : SpanFeatureComponent (atomOwner ⟨5204,by decide⟩) 128 (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5204_valid endpointValue5205_valid endpointPass5204_10
theorem atomReplay5204 : Numerics.SpanFeatureBounds (atomOwner ⟨5204,by decide⟩) (atomSpan ⟨5204,by decide⟩) (atomLeft ⟨5204,by decide⟩) (atomRight ⟨5204,by decide⟩) := by
  have hs : atomSpan ⟨5204,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5204,by decide⟩ = (⟨29110024043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5204,by decide⟩ = (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5204_0_0j0
  · exact n5204_0_0j1
  · exact n5204_0_0j2
  · exact n5204_0_0j3
  · exact n5204_0_0j4
  · exact n5204_0_0j5
  · exact n5204_0_0j6
  · exact n5204_0_0j7
  · exact n5204_0_0j8
  · exact n5204_0_0j9
  · exact n5204_0_0j10
private theorem n5205_0_0j0 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t0
private theorem n5205_0_0j1 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t1
private theorem n5205_0_0j2 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t2
private theorem n5205_0_0j3 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t3
private theorem n5205_0_0j5 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t5
private theorem n5205_0_0j6 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5205_0_0v (fun _ => activeSpan128) n5205_0_0t6
private theorem n5205_0_0j7 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t7
private theorem n5205_0_0j8 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t8
private theorem n5205_0_0j9 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5205_0_0v (by simp) n5205_0_0t9
private theorem n5205_0_0j4 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5205_valid endpointValue5206_valid endpointPass5205_4
private theorem n5205_0_0j10 : SpanFeatureComponent (atomOwner ⟨5205,by decide⟩) 128 (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5205_valid endpointValue5206_valid endpointPass5205_10
theorem atomReplay5205 : Numerics.SpanFeatureBounds (atomOwner ⟨5205,by decide⟩) (atomSpan ⟨5205,by decide⟩) (atomLeft ⟨5205,by decide⟩) (atomRight ⟨5205,by decide⟩) := by
  have hs : atomSpan ⟨5205,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5205,by decide⟩ = (⟨3638808233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5205,by decide⟩ = (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5205_0_0j0
  · exact n5205_0_0j1
  · exact n5205_0_0j2
  · exact n5205_0_0j3
  · exact n5205_0_0j4
  · exact n5205_0_0j5
  · exact n5205_0_0j6
  · exact n5205_0_0j7
  · exact n5205_0_0j8
  · exact n5205_0_0j9
  · exact n5205_0_0j10
private theorem n5206_0_0j0 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t0
private theorem n5206_0_0j1 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t1
private theorem n5206_0_0j2 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t2
private theorem n5206_0_0j3 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t3
private theorem n5206_0_0j5 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t5
private theorem n5206_0_0j6 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5206_0_0v (fun _ => activeSpan128) n5206_0_0t6
private theorem n5206_0_0j7 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t7
private theorem n5206_0_0j8 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t8
private theorem n5206_0_0j9 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5206_0_0v (by simp) n5206_0_0t9
private theorem n5206_0_0j4 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5206_valid endpointValue5207_valid endpointPass5206_4
private theorem n5206_0_0j10 : SpanFeatureComponent (atomOwner ⟨5206,by decide⟩) 128 (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) (⟨7107263,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5206_valid endpointValue5207_valid endpointPass5206_10
theorem atomReplay5206 : Numerics.SpanFeatureBounds (atomOwner ⟨5206,by decide⟩) (atomSpan ⟨5206,by decide⟩) (atomLeft ⟨5206,by decide⟩) (atomRight ⟨5206,by decide⟩) := by
  have hs : atomSpan ⟨5206,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5206,by decide⟩ = (⟨1078181763,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5206,by decide⟩ = (⟨7107263,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5206_0_0j0
  · exact n5206_0_0j1
  · exact n5206_0_0j2
  · exact n5206_0_0j3
  · exact n5206_0_0j4
  · exact n5206_0_0j5
  · exact n5206_0_0j6
  · exact n5206_0_0j7
  · exact n5206_0_0j8
  · exact n5206_0_0j9
  · exact n5206_0_0j10
private theorem n5207_0_0j0 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t0
private theorem n5207_0_0j1 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t1
private theorem n5207_0_0j2 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t2
private theorem n5207_0_0j3 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t3
private theorem n5207_0_0j5 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t5
private theorem n5207_0_0j6 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5207_0_0v (fun _ => activeSpan128) n5207_0_0t6
private theorem n5207_0_0j7 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t7
private theorem n5207_0_0j8 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t8
private theorem n5207_0_0j9 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5207_0_0v (by simp) n5207_0_0t9
private theorem n5207_0_0j4 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5207_valid endpointValue5208_valid endpointPass5207_4
private theorem n5207_0_0j10 : SpanFeatureComponent (atomOwner ⟨5207,by decide⟩) 128 (⟨7107263,11059200,by decide,by decide⟩ : ℚ) (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5207_valid endpointValue5208_valid endpointPass5207_10
theorem atomReplay5207 : Numerics.SpanFeatureBounds (atomOwner ⟨5207,by decide⟩) (atomSpan ⟨5207,by decide⟩) (atomLeft ⟨5207,by decide⟩) (atomRight ⟨5207,by decide⟩) := by
  have hs : atomSpan ⟨5207,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5207,by decide⟩ = (⟨7107263,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5207,by decide⟩ = (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5207_0_0j0
  · exact n5207_0_0j1
  · exact n5207_0_0j2
  · exact n5207_0_0j3
  · exact n5207_0_0j4
  · exact n5207_0_0j5
  · exact n5207_0_0j6
  · exact n5207_0_0j7
  · exact n5207_0_0j8
  · exact n5207_0_0j9
  · exact n5207_0_0j10
private theorem n5208_0_0j0 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t0
private theorem n5208_0_0j1 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t1
private theorem n5208_0_0j2 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t2
private theorem n5208_0_0j3 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t3
private theorem n5208_0_0j5 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t5
private theorem n5208_0_0j6 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5208_0_0v (fun _ => activeSpan128) n5208_0_0t6
private theorem n5208_0_0j7 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t7
private theorem n5208_0_0j8 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t8
private theorem n5208_0_0j9 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5208_0_0v (by simp) n5208_0_0t9
private theorem n5208_0_0j4 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5208_valid endpointValue5209_valid endpointPass5208_4
private theorem n5208_0_0j10 : SpanFeatureComponent (atomOwner ⟨5208,by decide⟩) 128 (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) (⟨134778853,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5208_valid endpointValue5209_valid endpointPass5208_10
theorem atomReplay5208 : Numerics.SpanFeatureBounds (atomOwner ⟨5208,by decide⟩) (atomSpan ⟨5208,by decide⟩) (atomLeft ⟨5208,by decide⟩) (atomRight ⟨5208,by decide⟩) := by
  have hs : atomSpan ⟨5208,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5208,by decide⟩ = (⟨29111790799,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5208,by decide⟩ = (⟨134778853,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5208_0_0j0
  · exact n5208_0_0j1
  · exact n5208_0_0j2
  · exact n5208_0_0j3
  · exact n5208_0_0j4
  · exact n5208_0_0j5
  · exact n5208_0_0j6
  · exact n5208_0_0j7
  · exact n5208_0_0j8
  · exact n5208_0_0j9
  · exact n5208_0_0j10
private theorem n5209_0_0j0 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t0
private theorem n5209_0_0j1 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t1
private theorem n5209_0_0j2 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t2
private theorem n5209_0_0j3 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t3
private theorem n5209_0_0j5 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t5
private theorem n5209_0_0j6 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5209_0_0v (fun _ => activeSpan128) n5209_0_0t6
private theorem n5209_0_0j7 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t7
private theorem n5209_0_0j8 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t8
private theorem n5209_0_0j9 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5209_0_0v (by simp) n5209_0_0t9
private theorem n5209_0_0j4 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5209_valid endpointValue5210_valid endpointPass5209_4
private theorem n5209_0_0j10 : SpanFeatureComponent (atomOwner ⟨5209,by decide⟩) 128 (⟨134778853,209715200,by decide,by decide⟩ : ℚ) (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5209_valid endpointValue5210_valid endpointPass5209_10
theorem atomReplay5209 : Numerics.SpanFeatureBounds (atomOwner ⟨5209,by decide⟩) (atomSpan ⟨5209,by decide⟩) (atomLeft ⟨5209,by decide⟩) (atomRight ⟨5209,by decide⟩) := by
  have hs : atomSpan ⟨5209,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5209,by decide⟩ = (⟨134778853,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5209,by decide⟩ = (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5209_0_0j0
  · exact n5209_0_0j1
  · exact n5209_0_0j2
  · exact n5209_0_0j3
  · exact n5209_0_0j4
  · exact n5209_0_0j5
  · exact n5209_0_0j6
  · exact n5209_0_0j7
  · exact n5209_0_0j8
  · exact n5209_0_0j9
  · exact n5209_0_0j10
private theorem n5210_0_0j0 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t0
private theorem n5210_0_0j1 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t1
private theorem n5210_0_0j2 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t2
private theorem n5210_0_0j3 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t3
private theorem n5210_0_0j5 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t5
private theorem n5210_0_0j6 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5210_0_0v (fun _ => activeSpan128) n5210_0_0t6
private theorem n5210_0_0j7 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t7
private theorem n5210_0_0j8 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t8
private theorem n5210_0_0j9 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5210_0_0v (by simp) n5210_0_0t9
private theorem n5210_0_0j4 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5210_valid endpointValue5211_valid endpointPass5210_4
private theorem n5210_0_0j10 : SpanFeatureComponent (atomOwner ⟨5210,by decide⟩) 128 (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) (⟨454892419,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5210_valid endpointValue5211_valid endpointPass5210_10
theorem atomReplay5210 : Numerics.SpanFeatureBounds (atomOwner ⟨5210,by decide⟩) (atomSpan ⟨5210,by decide⟩) (atomLeft ⟨5210,by decide⟩) (atomRight ⟨5210,by decide⟩) := by
  have hs : atomSpan ⟨5210,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5210,by decide⟩ = (⟨29112673589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5210,by decide⟩ = (⟨454892419,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5210_0_0j0
  · exact n5210_0_0j1
  · exact n5210_0_0j2
  · exact n5210_0_0j3
  · exact n5210_0_0j4
  · exact n5210_0_0j5
  · exact n5210_0_0j6
  · exact n5210_0_0j7
  · exact n5210_0_0j8
  · exact n5210_0_0j9
  · exact n5210_0_0j10
private theorem n5211_0_0j0 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t0
private theorem n5211_0_0j1 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t1
private theorem n5211_0_0j2 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t2
private theorem n5211_0_0j3 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t3
private theorem n5211_0_0j5 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t5
private theorem n5211_0_0j6 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5211_0_0v (fun _ => activeSpan128) n5211_0_0t6
private theorem n5211_0_0j7 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t7
private theorem n5211_0_0j8 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t8
private theorem n5211_0_0j9 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5211_0_0v (by simp) n5211_0_0t9
private theorem n5211_0_0j4 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5211_valid endpointValue5212_valid endpointPass5211_4
private theorem n5211_0_0j10 : SpanFeatureComponent (atomOwner ⟨5211,by decide⟩) 128 (⟨454892419,707788800,by decide,by decide⟩ : ℚ) (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5211_valid endpointValue5212_valid endpointPass5211_10
theorem atomReplay5211 : Numerics.SpanFeatureBounds (atomOwner ⟨5211,by decide⟩) (atomSpan ⟨5211,by decide⟩) (atomLeft ⟨5211,by decide⟩) (atomRight ⟨5211,by decide⟩) := by
  have hs : atomSpan ⟨5211,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5211,by decide⟩ = (⟨454892419,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5211,by decide⟩ = (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5211_0_0j0
  · exact n5211_0_0j1
  · exact n5211_0_0j2
  · exact n5211_0_0j3
  · exact n5211_0_0j4
  · exact n5211_0_0j5
  · exact n5211_0_0j6
  · exact n5211_0_0j7
  · exact n5211_0_0j8
  · exact n5211_0_0j9
  · exact n5211_0_0j10
private theorem n5212_0_0j0 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t0
private theorem n5212_0_0j1 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t1
private theorem n5212_0_0j2 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t2
private theorem n5212_0_0j3 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t3
private theorem n5212_0_0j5 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t5
private theorem n5212_0_0j6 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5212_0_0v (fun _ => activeSpan128) n5212_0_0t6
private theorem n5212_0_0j7 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t7
private theorem n5212_0_0j8 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t8
private theorem n5212_0_0j9 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5212_0_0v (by simp) n5212_0_0t9
private theorem n5212_0_0j4 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5212_valid endpointValue5213_valid endpointPass5212_4
private theorem n5212_0_0j10 : SpanFeatureComponent (atomOwner ⟨5212,by decide⟩) 128 (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5212_valid endpointValue5213_valid endpointPass5212_10
theorem atomReplay5212 : Numerics.SpanFeatureBounds (atomOwner ⟨5212,by decide⟩) (atomSpan ⟨5212,by decide⟩) (atomLeft ⟨5212,by decide⟩) (atomRight ⟨5212,by decide⟩) := by
  have hs : atomSpan ⟨5212,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5212,by decide⟩ = (⟨1078279849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5212,by decide⟩ = (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5212_0_0j0
  · exact n5212_0_0j1
  · exact n5212_0_0j2
  · exact n5212_0_0j3
  · exact n5212_0_0j4
  · exact n5212_0_0j5
  · exact n5212_0_0j6
  · exact n5212_0_0j7
  · exact n5212_0_0j8
  · exact n5212_0_0j9
  · exact n5212_0_0j10
private theorem n5213_0_0j0 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t0
private theorem n5213_0_0j1 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t1
private theorem n5213_0_0j2 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t2
private theorem n5213_0_0j3 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t3
private theorem n5213_0_0j5 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t5
private theorem n5213_0_0j6 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5213_0_0v (fun _ => activeSpan128) n5213_0_0t6
private theorem n5213_0_0j7 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t7
private theorem n5213_0_0j8 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t8
private theorem n5213_0_0j9 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5213_0_0v (by simp) n5213_0_0t9
private theorem n5213_0_0j4 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5213_valid endpointValue5214_valid endpointPass5213_4
private theorem n5213_0_0j10 : SpanFeatureComponent (atomOwner ⟨5213,by decide⟩) 128 (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5213_valid endpointValue5214_valid endpointPass5213_10
theorem atomReplay5213 : Numerics.SpanFeatureBounds (atomOwner ⟨5213,by decide⟩) (atomSpan ⟨5213,by decide⟩) (atomLeft ⟨5213,by decide⟩) (atomRight ⟨5213,by decide⟩) := by
  have hs : atomSpan ⟨5213,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5213,by decide⟩ = (⟨3639249613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5213,by decide⟩ = (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5213_0_0j0
  · exact n5213_0_0j1
  · exact n5213_0_0j2
  · exact n5213_0_0j3
  · exact n5213_0_0j4
  · exact n5213_0_0j5
  · exact n5213_0_0j6
  · exact n5213_0_0j7
  · exact n5213_0_0j8
  · exact n5213_0_0j9
  · exact n5213_0_0j10
private theorem n5214_0_0j0 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t0
private theorem n5214_0_0j1 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t1
private theorem n5214_0_0j2 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t2
private theorem n5214_0_0j3 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t3
private theorem n5214_0_0j5 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t5
private theorem n5214_0_0j6 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5214_0_0v (fun _ => activeSpan128) n5214_0_0t6
private theorem n5214_0_0j7 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t7
private theorem n5214_0_0j8 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t8
private theorem n5214_0_0j9 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5214_0_0v (by simp) n5214_0_0t9
private theorem n5214_0_0j4 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5214_valid endpointValue5215_valid endpointPass5214_4
private theorem n5214_0_0j10 : SpanFeatureComponent (atomOwner ⟨5214,by decide⟩) 128 (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) (⟨2106111,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5214_valid endpointValue5215_valid endpointPass5214_10
theorem atomReplay5214 : Numerics.SpanFeatureBounds (atomOwner ⟨5214,by decide⟩) (atomSpan ⟨5214,by decide⟩) (atomLeft ⟨5214,by decide⟩) (atomRight ⟨5214,by decide⟩) := by
  have hs : atomSpan ⟨5214,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5214,by decide⟩ = (⟨29114437753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5214,by decide⟩ = (⟨2106111,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5214_0_0j0
  · exact n5214_0_0j1
  · exact n5214_0_0j2
  · exact n5214_0_0j3
  · exact n5214_0_0j4
  · exact n5214_0_0j5
  · exact n5214_0_0j6
  · exact n5214_0_0j7
  · exact n5214_0_0j8
  · exact n5214_0_0j9
  · exact n5214_0_0j10
private theorem n5215_0_0j0 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t0
private theorem n5215_0_0j1 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t1
private theorem n5215_0_0j2 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t2
private theorem n5215_0_0j3 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t3
private theorem n5215_0_0j5 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t5
private theorem n5215_0_0j6 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5215_0_0v (fun _ => activeSpan128) n5215_0_0t6
private theorem n5215_0_0j7 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t7
private theorem n5215_0_0j8 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t8
private theorem n5215_0_0j9 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5215_0_0v (by simp) n5215_0_0t9
private theorem n5215_0_0j4 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5215_valid endpointValue5216_valid endpointPass5215_4
private theorem n5215_0_0j10 : SpanFeatureComponent (atomOwner ⟨5215,by decide⟩) 128 (⟨2106111,3276800,by decide,by decide⟩ : ℚ) (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5215_valid endpointValue5216_valid endpointPass5215_10
theorem atomReplay5215 : Numerics.SpanFeatureBounds (atomOwner ⟨5215,by decide⟩) (atomSpan ⟨5215,by decide⟩) (atomLeft ⟨5215,by decide⟩) (atomRight ⟨5215,by decide⟩) := by
  have hs : atomSpan ⟨5215,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5215,by decide⟩ = (⟨2106111,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5215,by decide⟩ = (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5215_0_0j0
  · exact n5215_0_0j1
  · exact n5215_0_0j2
  · exact n5215_0_0j3
  · exact n5215_0_0j4
  · exact n5215_0_0j5
  · exact n5215_0_0j6
  · exact n5215_0_0j7
  · exact n5215_0_0j8
  · exact n5215_0_0j9
  · exact n5215_0_0j10

theorem replayPart162 : CoversIndices AtomReplayed 5184 5216 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5184 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5184
  · intro h
    exact atomReplay5185
  · intro h
    exact atomReplay5186
  · intro h
    exact atomReplay5187
  · intro h
    exact atomReplay5188
  · intro h
    exact atomReplay5189
  · intro h
    exact atomReplay5190
  · intro h
    exact atomReplay5191
  · intro h
    exact atomReplay5192
  · intro h
    exact atomReplay5193
  · intro h
    exact atomReplay5194
  · intro h
    exact atomReplay5195
  · intro h
    exact atomReplay5196
  · intro h
    exact atomReplay5197
  · intro h
    exact atomReplay5198
  · intro h
    exact atomReplay5199
  · intro h
    exact atomReplay5200
  · intro h
    exact atomReplay5201
  · intro h
    exact atomReplay5202
  · intro h
    exact atomReplay5203
  · intro h
    exact atomReplay5204
  · intro h
    exact atomReplay5205
  · intro h
    exact atomReplay5206
  · intro h
    exact atomReplay5207
  · intro h
    exact atomReplay5208
  · intro h
    exact atomReplay5209
  · intro h
    exact atomReplay5210
  · intro h
    exact atomReplay5211
  · intro h
    exact atomReplay5212
  · intro h
    exact atomReplay5213
  · intro h
    exact atomReplay5214
  · intro h
    exact atomReplay5215
end Frankl.CertificateFeature
