import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part132
import Frankl.CertificateFeatureReplay.Part130
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4224_0_0j0 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t0
private theorem n4224_0_0j1 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t1
private theorem n4224_0_0j2 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t2
private theorem n4224_0_0j3 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t3
private theorem n4224_0_0j5 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t5
private theorem n4224_0_0j6 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4224_0_0v (fun _ => activeSpan126) n4224_0_0t6
private theorem n4224_0_0j7 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t7
private theorem n4224_0_0j8 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t8
private theorem n4224_0_0j9 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4224_0_0v (by simp) n4224_0_0t9
private theorem n4224_0_0j4 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4224_valid endpointValue4225_valid endpointPass4224_4
private theorem n4224_0_0j10 : SpanFeatureComponent (atomOwner ⟨4224,by decide⟩) 126 (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) (⟨449412371,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4224_valid endpointValue4225_valid endpointPass4224_10
theorem atomReplay4224 : Numerics.SpanFeatureBounds (atomOwner ⟨4224,by decide⟩) (atomSpan ⟨4224,by decide⟩) (atomLeft ⟨4224,by decide⟩) (atomRight ⟨4224,by decide⟩) := by
  have hs : atomSpan ⟨4224,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4224,by decide⟩ = (⟨3595274567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4224,by decide⟩ = (⟨449412371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4224_0_0j0
  · exact n4224_0_0j1
  · exact n4224_0_0j2
  · exact n4224_0_0j3
  · exact n4224_0_0j4
  · exact n4224_0_0j5
  · exact n4224_0_0j6
  · exact n4224_0_0j7
  · exact n4224_0_0j8
  · exact n4224_0_0j9
  · exact n4224_0_0j10
private theorem n4225_0_0j0 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t0
private theorem n4225_0_0j1 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t1
private theorem n4225_0_0j2 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t2
private theorem n4225_0_0j3 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t3
private theorem n4225_0_0j5 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t5
private theorem n4225_0_0j6 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4225_0_0v (fun _ => activeSpan126) n4225_0_0t6
private theorem n4225_0_0j7 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t7
private theorem n4225_0_0j8 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t8
private theorem n4225_0_0j9 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4225_0_0v (by simp) n4225_0_0t9
private theorem n4225_0_0j4 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4225_valid endpointValue4226_valid endpointPass4225_4
private theorem n4225_0_0j10 : SpanFeatureComponent (atomOwner ⟨4225,by decide⟩) 126 (⟨449412371,707788800,by decide,by decide⟩ : ℚ) (⟨133160087,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4225_valid endpointValue4226_valid endpointPass4225_10
theorem atomReplay4225 : Numerics.SpanFeatureBounds (atomOwner ⟨4225,by decide⟩) (atomSpan ⟨4225,by decide⟩) (atomLeft ⟨4225,by decide⟩) (atomRight ⟨4225,by decide⟩) := by
  have hs : atomSpan ⟨4225,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4225,by decide⟩ = (⟨449412371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4225,by decide⟩ = (⟨133160087,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4225_0_0j0
  · exact n4225_0_0j1
  · exact n4225_0_0j2
  · exact n4225_0_0j3
  · exact n4225_0_0j4
  · exact n4225_0_0j5
  · exact n4225_0_0j6
  · exact n4225_0_0j7
  · exact n4225_0_0j8
  · exact n4225_0_0j9
  · exact n4225_0_0j10
private theorem n4226_0_0j0 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t0
private theorem n4226_0_0j1 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t1
private theorem n4226_0_0j2 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t2
private theorem n4226_0_0j3 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t3
private theorem n4226_0_0j5 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t5
private theorem n4226_0_0j6 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4226_0_0v (fun _ => activeSpan126) n4226_0_0t6
private theorem n4226_0_0j7 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t7
private theorem n4226_0_0j8 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t8
private theorem n4226_0_0j9 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4226_0_0v (by simp) n4226_0_0t9
private theorem n4226_0_0j4 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4226_valid endpointValue4227_valid endpointPass4226_4
private theorem n4226_0_0j10 : SpanFeatureComponent (atomOwner ⟨4226,by decide⟩) 126 (⟨133160087,209715200,by decide,by decide⟩ : ℚ) (⟨56177261,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4226_valid endpointValue4227_valid endpointPass4226_10
theorem atomReplay4226 : Numerics.SpanFeatureBounds (atomOwner ⟨4226,by decide⟩) (atomSpan ⟨4226,by decide⟩) (atomLeft ⟨4226,by decide⟩) (atomRight ⟨4226,by decide⟩) := by
  have hs : atomSpan ⟨4226,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4226,by decide⟩ = (⟨133160087,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4226,by decide⟩ = (⟨56177261,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4226_0_0j0
  · exact n4226_0_0j1
  · exact n4226_0_0j2
  · exact n4226_0_0j3
  · exact n4226_0_0j4
  · exact n4226_0_0j5
  · exact n4226_0_0j6
  · exact n4226_0_0j7
  · exact n4226_0_0j8
  · exact n4226_0_0j9
  · exact n4226_0_0j10
private theorem n4227_0_0j0 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t0
private theorem n4227_0_0j1 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t1
private theorem n4227_0_0j2 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t2
private theorem n4227_0_0j3 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t3
private theorem n4227_0_0j5 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t5
private theorem n4227_0_0j6 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4227_0_0v (fun _ => activeSpan126) n4227_0_0t6
private theorem n4227_0_0j7 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t7
private theorem n4227_0_0j8 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t8
private theorem n4227_0_0j9 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4227_0_0v (by simp) n4227_0_0t9
private theorem n4227_0_0j4 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4227_valid endpointValue4228_valid endpointPass4227_4
private theorem n4227_0_0j10 : SpanFeatureComponent (atomOwner ⟨4227,by decide⟩) 126 (⟨56177261,88473600,by decide,by decide⟩ : ℚ) (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4227_valid endpointValue4228_valid endpointPass4227_10
theorem atomReplay4227 : Numerics.SpanFeatureBounds (atomOwner ⟨4227,by decide⟩) (atomSpan ⟨4227,by decide⟩) (atomLeft ⟨4227,by decide⟩) (atomRight ⟨4227,by decide⟩) := by
  have hs : atomSpan ⟨4227,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4227,by decide⟩ = (⟨56177261,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4227,by decide⟩ = (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4227_0_0j0
  · exact n4227_0_0j1
  · exact n4227_0_0j2
  · exact n4227_0_0j3
  · exact n4227_0_0j4
  · exact n4227_0_0j5
  · exact n4227_0_0j6
  · exact n4227_0_0j7
  · exact n4227_0_0j8
  · exact n4227_0_0j9
  · exact n4227_0_0j10
private theorem n4228_0_0j0 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t0
private theorem n4228_0_0j1 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t1
private theorem n4228_0_0j2 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t2
private theorem n4228_0_0j3 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t3
private theorem n4228_0_0j5 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t5
private theorem n4228_0_0j6 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4228_0_0v (fun _ => activeSpan126) n4228_0_0t6
private theorem n4228_0_0j7 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t7
private theorem n4228_0_0j8 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t8
private theorem n4228_0_0j9 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4228_0_0v (by simp) n4228_0_0t9
private theorem n4228_0_0j4 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4228_valid endpointValue4229_valid endpointPass4228_4
private theorem n4228_0_0j10 : SpanFeatureComponent (atomOwner ⟨4228,by decide⟩) 126 (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) (⟨16645307,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4228_valid endpointValue4229_valid endpointPass4228_10
theorem atomReplay4228 : Numerics.SpanFeatureBounds (atomOwner ⟨4228,by decide⟩) (atomSpan ⟨4228,by decide⟩) (atomLeft ⟨4228,by decide⟩) (atomRight ⟨4228,by decide⟩) := by
  have hs : atomSpan ⟨4228,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4228,by decide⟩ = (⟨3595366027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4228,by decide⟩ = (⟨16645307,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4228_0_0j0
  · exact n4228_0_0j1
  · exact n4228_0_0j2
  · exact n4228_0_0j3
  · exact n4228_0_0j4
  · exact n4228_0_0j5
  · exact n4228_0_0j6
  · exact n4228_0_0j7
  · exact n4228_0_0j8
  · exact n4228_0_0j9
  · exact n4228_0_0j10
private theorem n4229_0_0j0 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t0
private theorem n4229_0_0j1 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t1
private theorem n4229_0_0j2 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t2
private theorem n4229_0_0j3 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t3
private theorem n4229_0_0j5 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t5
private theorem n4229_0_0j6 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4229_0_0v (fun _ => activeSpan126) n4229_0_0t6
private theorem n4229_0_0j7 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t7
private theorem n4229_0_0j8 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t8
private theorem n4229_0_0j9 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4229_0_0v (by simp) n4229_0_0t9
private theorem n4229_0_0j4 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4229_valid endpointValue4230_valid endpointPass4229_4
private theorem n4229_0_0j10 : SpanFeatureComponent (atomOwner ⟨4229,by decide⟩) 126 (⟨16645307,26214400,by decide,by decide⟩ : ℚ) (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4229_valid endpointValue4230_valid endpointPass4229_10
theorem atomReplay4229 : Numerics.SpanFeatureBounds (atomOwner ⟨4229,by decide⟩) (atomSpan ⟨4229,by decide⟩) (atomLeft ⟨4229,by decide⟩) (atomRight ⟨4229,by decide⟩) := by
  have hs : atomSpan ⟨4229,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4229,by decide⟩ = (⟨16645307,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4229,by decide⟩ = (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4229_0_0j0
  · exact n4229_0_0j1
  · exact n4229_0_0j2
  · exact n4229_0_0j3
  · exact n4229_0_0j4
  · exact n4229_0_0j5
  · exact n4229_0_0j6
  · exact n4229_0_0j7
  · exact n4229_0_0j8
  · exact n4229_0_0j9
  · exact n4229_0_0j10
private theorem n4230_0_0j0 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t0
private theorem n4230_0_0j1 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t1
private theorem n4230_0_0j2 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t2
private theorem n4230_0_0j3 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t3
private theorem n4230_0_0j5 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t5
private theorem n4230_0_0j6 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4230_0_0v (fun _ => activeSpan126) n4230_0_0t6
private theorem n4230_0_0j7 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t7
private theorem n4230_0_0j8 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t8
private theorem n4230_0_0j9 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4230_0_0v (by simp) n4230_0_0t9
private theorem n4230_0_0j4 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4230_valid endpointValue4231_valid endpointPass4230_4
private theorem n4230_0_0j10 : SpanFeatureComponent (atomOwner ⟨4230,by decide⟩) 126 (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) (⟨877789,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4230_valid endpointValue4231_valid endpointPass4230_10
theorem atomReplay4230 : Numerics.SpanFeatureBounds (atomOwner ⟨4230,by decide⟩) (atomSpan ⟨4230,by decide⟩) (atomLeft ⟨4230,by decide⟩) (atomRight ⟨4230,by decide⟩) := by
  have hs : atomSpan ⟨4230,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4230,by decide⟩ = (⟨3595405553,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4230,by decide⟩ = (⟨877789,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4230_0_0j0
  · exact n4230_0_0j1
  · exact n4230_0_0j2
  · exact n4230_0_0j3
  · exact n4230_0_0j4
  · exact n4230_0_0j5
  · exact n4230_0_0j6
  · exact n4230_0_0j7
  · exact n4230_0_0j8
  · exact n4230_0_0j9
  · exact n4230_0_0j10
private theorem n4231_0_0j0 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t0
private theorem n4231_0_0j1 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t1
private theorem n4231_0_0j2 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t2
private theorem n4231_0_0j3 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t3
private theorem n4231_0_0j5 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t5
private theorem n4231_0_0j6 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4231_0_0v (fun _ => activeSpan126) n4231_0_0t6
private theorem n4231_0_0j7 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t7
private theorem n4231_0_0j8 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t8
private theorem n4231_0_0j9 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4231_0_0v (by simp) n4231_0_0t9
private theorem n4231_0_0j4 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4231_valid endpointValue4232_valid endpointPass4231_4
private theorem n4231_0_0j10 : SpanFeatureComponent (atomOwner ⟨4231,by decide⟩) 126 (⟨877789,1382400,by decide,by decide⟩ : ℚ) (⟨449432119,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4231_valid endpointValue4232_valid endpointPass4231_10
theorem atomReplay4231 : Numerics.SpanFeatureBounds (atomOwner ⟨4231,by decide⟩) (atomSpan ⟨4231,by decide⟩) (atomLeft ⟨4231,by decide⟩) (atomRight ⟨4231,by decide⟩) := by
  have hs : atomSpan ⟨4231,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4231,by decide⟩ = (⟨877789,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4231,by decide⟩ = (⟨449432119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4231_0_0j0
  · exact n4231_0_0j1
  · exact n4231_0_0j2
  · exact n4231_0_0j3
  · exact n4231_0_0j4
  · exact n4231_0_0j5
  · exact n4231_0_0j6
  · exact n4231_0_0j7
  · exact n4231_0_0j8
  · exact n4231_0_0j9
  · exact n4231_0_0j10
private theorem n4232_0_0j0 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t0
private theorem n4232_0_0j1 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t1
private theorem n4232_0_0j2 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t2
private theorem n4232_0_0j3 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t3
private theorem n4232_0_0j5 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t5
private theorem n4232_0_0j6 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4232_0_0v (fun _ => activeSpan126) n4232_0_0t6
private theorem n4232_0_0j7 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t7
private theorem n4232_0_0j8 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t8
private theorem n4232_0_0j9 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4232_0_0v (by simp) n4232_0_0t9
private theorem n4232_0_0j4 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4232_valid endpointValue4233_valid endpointPass4232_4
private theorem n4232_0_0j10 : SpanFeatureComponent (atomOwner ⟨4232,by decide⟩) 126 (⟨449432119,707788800,by decide,by decide⟩ : ℚ) (⟨2080721,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4232_valid endpointValue4233_valid endpointPass4232_10
theorem atomReplay4232 : Numerics.SpanFeatureBounds (atomOwner ⟨4232,by decide⟩) (atomSpan ⟨4232,by decide⟩) (atomLeft ⟨4232,by decide⟩) (atomRight ⟨4232,by decide⟩) := by
  have hs : atomSpan ⟨4232,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4232,by decide⟩ = (⟨449432119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4232,by decide⟩ = (⟨2080721,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4232_0_0j0
  · exact n4232_0_0j1
  · exact n4232_0_0j2
  · exact n4232_0_0j3
  · exact n4232_0_0j4
  · exact n4232_0_0j5
  · exact n4232_0_0j6
  · exact n4232_0_0j7
  · exact n4232_0_0j8
  · exact n4232_0_0j9
  · exact n4232_0_0j10
private theorem n4233_0_0j0 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t0
private theorem n4233_0_0j1 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t1
private theorem n4233_0_0j2 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t2
private theorem n4233_0_0j3 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t3
private theorem n4233_0_0j5 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t5
private theorem n4233_0_0j6 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4233_0_0v (fun _ => activeSpan126) n4233_0_0t6
private theorem n4233_0_0j7 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t7
private theorem n4233_0_0j8 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t8
private theorem n4233_0_0j9 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4233_0_0v (by simp) n4233_0_0t9
private theorem n4233_0_0j4 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4233_valid endpointValue4234_valid endpointPass4233_4
private theorem n4233_0_0j10 : SpanFeatureComponent (atomOwner ⟨4233,by decide⟩) 126 (⟨2080721,3276800,by decide,by decide⟩ : ℚ) (⟨449438813,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4233_valid endpointValue4234_valid endpointPass4233_10
theorem atomReplay4233 : Numerics.SpanFeatureBounds (atomOwner ⟨4233,by decide⟩) (atomSpan ⟨4233,by decide⟩) (atomLeft ⟨4233,by decide⟩) (atomRight ⟨4233,by decide⟩) := by
  have hs : atomSpan ⟨4233,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4233,by decide⟩ = (⟨2080721,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4233,by decide⟩ = (⟨449438813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4233_0_0j0
  · exact n4233_0_0j1
  · exact n4233_0_0j2
  · exact n4233_0_0j3
  · exact n4233_0_0j4
  · exact n4233_0_0j5
  · exact n4233_0_0j6
  · exact n4233_0_0j7
  · exact n4233_0_0j8
  · exact n4233_0_0j9
  · exact n4233_0_0j10
private theorem n4234_0_0j0 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t0
private theorem n4234_0_0j1 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t1
private theorem n4234_0_0j2 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t2
private theorem n4234_0_0j3 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t3
private theorem n4234_0_0j5 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t5
private theorem n4234_0_0j6 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4234_0_0v (fun _ => activeSpan126) n4234_0_0t6
private theorem n4234_0_0j7 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t7
private theorem n4234_0_0j8 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t8
private theorem n4234_0_0j9 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4234_0_0v (by simp) n4234_0_0t9
private theorem n4234_0_0j4 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4234_valid endpointValue4235_valid endpointPass4234_4
private theorem n4234_0_0j10 : SpanFeatureComponent (atomOwner ⟨4234,by decide⟩) 126 (⟨449438813,707788800,by decide,by decide⟩ : ℚ) (⟨7022521,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4234_valid endpointValue4235_valid endpointPass4234_10
theorem atomReplay4234 : Numerics.SpanFeatureBounds (atomOwner ⟨4234,by decide⟩) (atomSpan ⟨4234,by decide⟩) (atomLeft ⟨4234,by decide⟩) (atomRight ⟨4234,by decide⟩) := by
  have hs : atomSpan ⟨4234,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4234,by decide⟩ = (⟨449438813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4234,by decide⟩ = (⟨7022521,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4234_0_0j0
  · exact n4234_0_0j1
  · exact n4234_0_0j2
  · exact n4234_0_0j3
  · exact n4234_0_0j4
  · exact n4234_0_0j5
  · exact n4234_0_0j6
  · exact n4234_0_0j7
  · exact n4234_0_0j8
  · exact n4234_0_0j9
  · exact n4234_0_0j10
private theorem n4235_0_0j0 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t0
private theorem n4235_0_0j1 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t1
private theorem n4235_0_0j2 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t2
private theorem n4235_0_0j3 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t3
private theorem n4235_0_0j5 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t5
private theorem n4235_0_0j6 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4235_0_0v (fun _ => activeSpan126) n4235_0_0t6
private theorem n4235_0_0j7 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t7
private theorem n4235_0_0j8 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t8
private theorem n4235_0_0j9 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4235_0_0v (by simp) n4235_0_0t9
private theorem n4235_0_0j4 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4235_valid endpointValue4236_valid endpointPass4235_4
private theorem n4235_0_0j10 : SpanFeatureComponent (atomOwner ⟨4235,by decide⟩) 126 (⟨7022521,11059200,by decide,by decide⟩ : ℚ) (⟨56180593,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4235_valid endpointValue4236_valid endpointPass4235_10
theorem atomReplay4235 : Numerics.SpanFeatureBounds (atomOwner ⟨4235,by decide⟩) (atomSpan ⟨4235,by decide⟩) (atomLeft ⟨4235,by decide⟩) (atomRight ⟨4235,by decide⟩) := by
  have hs : atomSpan ⟨4235,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4235,by decide⟩ = (⟨7022521,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4235,by decide⟩ = (⟨56180593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4235_0_0j0
  · exact n4235_0_0j1
  · exact n4235_0_0j2
  · exact n4235_0_0j3
  · exact n4235_0_0j4
  · exact n4235_0_0j5
  · exact n4235_0_0j6
  · exact n4235_0_0j7
  · exact n4235_0_0j8
  · exact n4235_0_0j9
  · exact n4235_0_0j10
private theorem n4236_0_0j0 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t0
private theorem n4236_0_0j1 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t1
private theorem n4236_0_0j2 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t2
private theorem n4236_0_0j3 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t3
private theorem n4236_0_0j5 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t5
private theorem n4236_0_0j6 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4236_0_0v (fun _ => activeSpan126) n4236_0_0t6
private theorem n4236_0_0j7 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t7
private theorem n4236_0_0j8 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t8
private theorem n4236_0_0j9 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4236_0_0v (by simp) n4236_0_0t9
private theorem n4236_0_0j4 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4236_valid endpointValue4237_valid endpointPass4236_4
private theorem n4236_0_0j10 : SpanFeatureComponent (atomOwner ⟨4236,by decide⟩) 126 (⟨56180593,88473600,by decide,by decide⟩ : ℚ) (⟨127,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4236_valid endpointValue4237_valid endpointPass4236_10
theorem atomReplay4236 : Numerics.SpanFeatureBounds (atomOwner ⟨4236,by decide⟩) (atomSpan ⟨4236,by decide⟩) (atomLeft ⟨4236,by decide⟩) (atomRight ⟨4236,by decide⟩) := by
  have hs : atomSpan ⟨4236,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4236,by decide⟩ = (⟨56180593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4236,by decide⟩ = (⟨127,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4236_0_0j0
  · exact n4236_0_0j1
  · exact n4236_0_0j2
  · exact n4236_0_0j3
  · exact n4236_0_0j4
  · exact n4236_0_0j5
  · exact n4236_0_0j6
  · exact n4236_0_0j7
  · exact n4236_0_0j8
  · exact n4236_0_0j9
  · exact n4236_0_0j10
private theorem n4237_0_0j0 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t0
private theorem n4237_0_0j1 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t1
private theorem n4237_0_0j2 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t2
private theorem n4237_0_0j3 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t3
private theorem n4237_0_0j5 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t5
private theorem n4237_0_0j6 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4237_0_0v (fun _ => activeSpan127) n4237_0_0t6
private theorem n4237_0_0j7 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t7
private theorem n4237_0_0j8 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t8
private theorem n4237_0_0j9 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4237_0_0v (by simp) n4237_0_0t9
private theorem n4237_0_0j4 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4237_valid endpointValue4238_valid endpointPass4237_4
private theorem n4237_0_0j10 : SpanFeatureComponent (atomOwner ⟨4237,by decide⟩) 127 (⟨127,200,by decide,by decide⟩ : ℚ) (⟨56180879,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4237_valid endpointValue4238_valid endpointPass4237_10
theorem atomReplay4237 : Numerics.SpanFeatureBounds (atomOwner ⟨4237,by decide⟩) (atomSpan ⟨4237,by decide⟩) (atomLeft ⟨4237,by decide⟩) (atomRight ⟨4237,by decide⟩) := by
  have hs : atomSpan ⟨4237,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4237,by decide⟩ = (⟨127,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4237,by decide⟩ = (⟨56180879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4237_0_0j0
  · exact n4237_0_0j1
  · exact n4237_0_0j2
  · exact n4237_0_0j3
  · exact n4237_0_0j4
  · exact n4237_0_0j5
  · exact n4237_0_0j6
  · exact n4237_0_0j7
  · exact n4237_0_0j8
  · exact n4237_0_0j9
  · exact n4237_0_0j10
private theorem n4238_0_0j0 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t0
private theorem n4238_0_0j1 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t1
private theorem n4238_0_0j2 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t2
private theorem n4238_0_0j3 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t3
private theorem n4238_0_0j5 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t5
private theorem n4238_0_0j6 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4238_0_0v (fun _ => activeSpan127) n4238_0_0t6
private theorem n4238_0_0j7 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t7
private theorem n4238_0_0j8 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t8
private theorem n4238_0_0j9 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4238_0_0v (by simp) n4238_0_0t9
private theorem n4238_0_0j4 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4238_valid endpointValue4239_valid endpointPass4238_4
private theorem n4238_0_0j10 : SpanFeatureComponent (atomOwner ⟨4238,by decide⟩) 127 (⟨56180879,88473600,by decide,by decide⟩ : ℚ) (⟨7022663,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4238_valid endpointValue4239_valid endpointPass4238_10
theorem atomReplay4238 : Numerics.SpanFeatureBounds (atomOwner ⟨4238,by decide⟩) (atomSpan ⟨4238,by decide⟩) (atomLeft ⟨4238,by decide⟩) (atomRight ⟨4238,by decide⟩) := by
  have hs : atomSpan ⟨4238,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4238,by decide⟩ = (⟨56180879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4238,by decide⟩ = (⟨7022663,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4238_0_0j0
  · exact n4238_0_0j1
  · exact n4238_0_0j2
  · exact n4238_0_0j3
  · exact n4238_0_0j4
  · exact n4238_0_0j5
  · exact n4238_0_0j6
  · exact n4238_0_0j7
  · exact n4238_0_0j8
  · exact n4238_0_0j9
  · exact n4238_0_0j10
private theorem n4239_0_0j0 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t0
private theorem n4239_0_0j1 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t1
private theorem n4239_0_0j2 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t2
private theorem n4239_0_0j3 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t3
private theorem n4239_0_0j5 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t5
private theorem n4239_0_0j6 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4239_0_0v (fun _ => activeSpan127) n4239_0_0t6
private theorem n4239_0_0j7 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t7
private theorem n4239_0_0j8 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t8
private theorem n4239_0_0j9 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4239_0_0v (by simp) n4239_0_0t9
private theorem n4239_0_0j4 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4239_valid endpointValue4240_valid endpointPass4239_4
private theorem n4239_0_0j10 : SpanFeatureComponent (atomOwner ⟨4239,by decide⟩) 127 (⟨7022663,11059200,by decide,by decide⟩ : ℚ) (⟨449452963,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4239_valid endpointValue4240_valid endpointPass4239_10
theorem atomReplay4239 : Numerics.SpanFeatureBounds (atomOwner ⟨4239,by decide⟩) (atomSpan ⟨4239,by decide⟩) (atomLeft ⟨4239,by decide⟩) (atomRight ⟨4239,by decide⟩) := by
  have hs : atomSpan ⟨4239,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4239,by decide⟩ = (⟨7022663,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4239,by decide⟩ = (⟨449452963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4239_0_0j0
  · exact n4239_0_0j1
  · exact n4239_0_0j2
  · exact n4239_0_0j3
  · exact n4239_0_0j4
  · exact n4239_0_0j5
  · exact n4239_0_0j6
  · exact n4239_0_0j7
  · exact n4239_0_0j8
  · exact n4239_0_0j9
  · exact n4239_0_0j10
private theorem n4240_0_0j0 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t0
private theorem n4240_0_0j1 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t1
private theorem n4240_0_0j2 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t2
private theorem n4240_0_0j3 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t3
private theorem n4240_0_0j5 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t5
private theorem n4240_0_0j6 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4240_0_0v (fun _ => activeSpan127) n4240_0_0t6
private theorem n4240_0_0j7 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t7
private theorem n4240_0_0j8 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t8
private theorem n4240_0_0j9 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4240_0_0v (by simp) n4240_0_0t9
private theorem n4240_0_0j4 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4240_valid endpointValue4241_valid endpointPass4240_4
private theorem n4240_0_0j10 : SpanFeatureComponent (atomOwner ⟨4240,by decide⟩) 127 (⟨449452963,707788800,by decide,by decide⟩ : ℚ) (⟨416163,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4240_valid endpointValue4241_valid endpointPass4240_10
theorem atomReplay4240 : Numerics.SpanFeatureBounds (atomOwner ⟨4240,by decide⟩) (atomSpan ⟨4240,by decide⟩) (atomLeft ⟨4240,by decide⟩) (atomRight ⟨4240,by decide⟩) := by
  have hs : atomSpan ⟨4240,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4240,by decide⟩ = (⟨449452963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4240,by decide⟩ = (⟨416163,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4240_0_0j0
  · exact n4240_0_0j1
  · exact n4240_0_0j2
  · exact n4240_0_0j3
  · exact n4240_0_0j4
  · exact n4240_0_0j5
  · exact n4240_0_0j6
  · exact n4240_0_0j7
  · exact n4240_0_0j8
  · exact n4240_0_0j9
  · exact n4240_0_0j10
private theorem n4241_0_0j0 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t0
private theorem n4241_0_0j1 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t1
private theorem n4241_0_0j2 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t2
private theorem n4241_0_0j3 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t3
private theorem n4241_0_0j5 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t5
private theorem n4241_0_0j6 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4241_0_0v (fun _ => activeSpan127) n4241_0_0t6
private theorem n4241_0_0j7 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t7
private theorem n4241_0_0j8 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t8
private theorem n4241_0_0j9 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4241_0_0v (by simp) n4241_0_0t9
private theorem n4241_0_0j4 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4241_valid endpointValue4242_valid endpointPass4241_4
private theorem n4241_0_0j10 : SpanFeatureComponent (atomOwner ⟨4241,by decide⟩) 127 (⟨416163,655360,by decide,by decide⟩ : ℚ) (⟨449459657,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4241_valid endpointValue4242_valid endpointPass4241_10
theorem atomReplay4241 : Numerics.SpanFeatureBounds (atomOwner ⟨4241,by decide⟩) (atomSpan ⟨4241,by decide⟩) (atomLeft ⟨4241,by decide⟩) (atomRight ⟨4241,by decide⟩) := by
  have hs : atomSpan ⟨4241,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4241,by decide⟩ = (⟨416163,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4241,by decide⟩ = (⟨449459657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4241_0_0j0
  · exact n4241_0_0j1
  · exact n4241_0_0j2
  · exact n4241_0_0j3
  · exact n4241_0_0j4
  · exact n4241_0_0j5
  · exact n4241_0_0j6
  · exact n4241_0_0j7
  · exact n4241_0_0j8
  · exact n4241_0_0j9
  · exact n4241_0_0j10
private theorem n4242_0_0j0 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t0
private theorem n4242_0_0j1 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t1
private theorem n4242_0_0j2 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t2
private theorem n4242_0_0j3 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t3
private theorem n4242_0_0j5 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t5
private theorem n4242_0_0j6 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4242_0_0v (fun _ => activeSpan127) n4242_0_0t6
private theorem n4242_0_0j7 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t7
private theorem n4242_0_0j8 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t8
private theorem n4242_0_0j9 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4242_0_0v (by simp) n4242_0_0t9
private theorem n4242_0_0j4 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4242_valid endpointValue4243_valid endpointPass4242_4
private theorem n4242_0_0j10 : SpanFeatureComponent (atomOwner ⟨4242,by decide⟩) 127 (⟨449459657,707788800,by decide,by decide⟩ : ℚ) (⟨877859,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4242_valid endpointValue4243_valid endpointPass4242_10
theorem atomReplay4242 : Numerics.SpanFeatureBounds (atomOwner ⟨4242,by decide⟩) (atomSpan ⟨4242,by decide⟩) (atomLeft ⟨4242,by decide⟩) (atomRight ⟨4242,by decide⟩) := by
  have hs : atomSpan ⟨4242,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4242,by decide⟩ = (⟨449459657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4242,by decide⟩ = (⟨877859,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4242_0_0j0
  · exact n4242_0_0j1
  · exact n4242_0_0j2
  · exact n4242_0_0j3
  · exact n4242_0_0j4
  · exact n4242_0_0j5
  · exact n4242_0_0j6
  · exact n4242_0_0j7
  · exact n4242_0_0j8
  · exact n4242_0_0j9
  · exact n4242_0_0j10
private theorem n4243_0_0j0 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t0
private theorem n4243_0_0j1 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t1
private theorem n4243_0_0j2 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t2
private theorem n4243_0_0j3 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t3
private theorem n4243_0_0j5 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t5
private theorem n4243_0_0j6 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4243_0_0v (fun _ => activeSpan127) n4243_0_0t6
private theorem n4243_0_0j7 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t7
private theorem n4243_0_0j8 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t8
private theorem n4243_0_0j9 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4243_0_0v (by simp) n4243_0_0t9
private theorem n4243_0_0j4 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4243_valid endpointValue4244_valid endpointPass4243_4
private theorem n4243_0_0j10 : SpanFeatureComponent (atomOwner ⟨4243,by decide⟩) 127 (⟨877859,1382400,by decide,by decide⟩ : ℚ) (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4243_valid endpointValue4244_valid endpointPass4243_10
theorem atomReplay4243 : Numerics.SpanFeatureBounds (atomOwner ⟨4243,by decide⟩) (atomSpan ⟨4243,by decide⟩) (atomLeft ⟨4243,by decide⟩) (atomRight ⟨4243,by decide⟩) := by
  have hs : atomSpan ⟨4243,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4243,by decide⟩ = (⟨877859,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4243,by decide⟩ = (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4243_0_0j0
  · exact n4243_0_0j1
  · exact n4243_0_0j2
  · exact n4243_0_0j3
  · exact n4243_0_0j4
  · exact n4243_0_0j5
  · exact n4243_0_0j6
  · exact n4243_0_0j7
  · exact n4243_0_0j8
  · exact n4243_0_0j9
  · exact n4243_0_0j10
private theorem n4244_0_0j0 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t0
private theorem n4244_0_0j1 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t1
private theorem n4244_0_0j2 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t2
private theorem n4244_0_0j3 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t3
private theorem n4244_0_0j5 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t5
private theorem n4244_0_0j6 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4244_0_0v (fun _ => activeSpan127) n4244_0_0t6
private theorem n4244_0_0j7 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t7
private theorem n4244_0_0j8 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t8
private theorem n4244_0_0j9 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4244_0_0v (by simp) n4244_0_0t9
private theorem n4244_0_0j4 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4244_valid endpointValue4245_valid endpointPass4244_4
private theorem n4244_0_0j10 : SpanFeatureComponent (atomOwner ⟨4244,by decide⟩) 127 (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) (⟨16646981,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4244_valid endpointValue4245_valid endpointPass4244_10
theorem atomReplay4244 : Numerics.SpanFeatureBounds (atomOwner ⟨4244,by decide⟩) (atomSpan ⟨4244,by decide⟩) (atomLeft ⟨4244,by decide⟩) (atomRight ⟨4244,by decide⟩) := by
  have hs : atomSpan ⟨4244,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4244,by decide⟩ = (⟨719145731,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4244,by decide⟩ = (⟨16646981,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4244_0_0j0
  · exact n4244_0_0j1
  · exact n4244_0_0j2
  · exact n4244_0_0j3
  · exact n4244_0_0j4
  · exact n4244_0_0j5
  · exact n4244_0_0j6
  · exact n4244_0_0j7
  · exact n4244_0_0j8
  · exact n4244_0_0j9
  · exact n4244_0_0j10
private theorem n4245_0_0j0 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t0
private theorem n4245_0_0j1 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t1
private theorem n4245_0_0j2 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t2
private theorem n4245_0_0j3 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t3
private theorem n4245_0_0j5 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t5
private theorem n4245_0_0j6 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4245_0_0v (fun _ => activeSpan127) n4245_0_0t6
private theorem n4245_0_0j7 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t7
private theorem n4245_0_0j8 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t8
private theorem n4245_0_0j9 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4245_0_0v (by simp) n4245_0_0t9
private theorem n4245_0_0j4 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4245_valid endpointValue4246_valid endpointPass4245_4
private theorem n4245_0_0j10 : SpanFeatureComponent (atomOwner ⟨4245,by decide⟩) 127 (⟨16646981,26214400,by decide,by decide⟩ : ℚ) (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4245_valid endpointValue4246_valid endpointPass4245_10
theorem atomReplay4245 : Numerics.SpanFeatureBounds (atomOwner ⟨4245,by decide⟩) (atomSpan ⟨4245,by decide⟩) (atomLeft ⟨4245,by decide⟩) (atomRight ⟨4245,by decide⟩) := by
  have hs : atomSpan ⟨4245,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4245,by decide⟩ = (⟨16646981,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4245,by decide⟩ = (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4245_0_0j0
  · exact n4245_0_0j1
  · exact n4245_0_0j2
  · exact n4245_0_0j3
  · exact n4245_0_0j4
  · exact n4245_0_0j5
  · exact n4245_0_0j6
  · exact n4245_0_0j7
  · exact n4245_0_0j8
  · exact n4245_0_0j9
  · exact n4245_0_0j10
private theorem n4246_0_0j0 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t0
private theorem n4246_0_0j1 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t1
private theorem n4246_0_0j2 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t2
private theorem n4246_0_0j3 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t3
private theorem n4246_0_0j5 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t5
private theorem n4246_0_0j6 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4246_0_0v (fun _ => activeSpan127) n4246_0_0t6
private theorem n4246_0_0j7 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t7
private theorem n4246_0_0j8 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t8
private theorem n4246_0_0j9 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4246_0_0v (by simp) n4246_0_0t9
private theorem n4246_0_0j4 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4246_valid endpointValue4247_valid endpointPass4246_4
private theorem n4246_0_0j10 : SpanFeatureComponent (atomOwner ⟨4246,by decide⟩) 127 (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) (⟨56184211,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4246_valid endpointValue4247_valid endpointPass4246_10
theorem atomReplay4246 : Numerics.SpanFeatureBounds (atomOwner ⟨4246,by decide⟩) (atomSpan ⟨4246,by decide⟩) (atomLeft ⟨4246,by decide⟩) (atomRight ⟨4246,by decide⟩) := by
  have hs : atomSpan ⟨4246,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4246,by decide⟩ = (⟨3595768181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4246,by decide⟩ = (⟨56184211,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4246_0_0j0
  · exact n4246_0_0j1
  · exact n4246_0_0j2
  · exact n4246_0_0j3
  · exact n4246_0_0j4
  · exact n4246_0_0j5
  · exact n4246_0_0j6
  · exact n4246_0_0j7
  · exact n4246_0_0j8
  · exact n4246_0_0j9
  · exact n4246_0_0j10
private theorem n4247_0_0j0 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t0
private theorem n4247_0_0j1 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t1
private theorem n4247_0_0j2 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t2
private theorem n4247_0_0j3 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t3
private theorem n4247_0_0j5 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t5
private theorem n4247_0_0j6 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4247_0_0v (fun _ => activeSpan127) n4247_0_0t6
private theorem n4247_0_0j7 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t7
private theorem n4247_0_0j8 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t8
private theorem n4247_0_0j9 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4247_0_0v (by simp) n4247_0_0t9
private theorem n4247_0_0j4 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4247_valid endpointValue4248_valid endpointPass4247_4
private theorem n4247_0_0j10 : SpanFeatureComponent (atomOwner ⟨4247,by decide⟩) 127 (⟨56184211,88473600,by decide,by decide⟩ : ℚ) (⟨133178217,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4247_valid endpointValue4248_valid endpointPass4247_10
theorem atomReplay4247 : Numerics.SpanFeatureBounds (atomOwner ⟨4247,by decide⟩) (atomSpan ⟨4247,by decide⟩) (atomLeft ⟨4247,by decide⟩) (atomRight ⟨4247,by decide⟩) := by
  have hs : atomSpan ⟨4247,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4247,by decide⟩ = (⟨56184211,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4247,by decide⟩ = (⟨133178217,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4247_0_0j0
  · exact n4247_0_0j1
  · exact n4247_0_0j2
  · exact n4247_0_0j3
  · exact n4247_0_0j4
  · exact n4247_0_0j5
  · exact n4247_0_0j6
  · exact n4247_0_0j7
  · exact n4247_0_0j8
  · exact n4247_0_0j9
  · exact n4247_0_0j10
private theorem n4248_0_0j0 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t0
private theorem n4248_0_0j1 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t1
private theorem n4248_0_0j2 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t2
private theorem n4248_0_0j3 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t3
private theorem n4248_0_0j5 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t5
private theorem n4248_0_0j6 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4248_0_0v (fun _ => activeSpan127) n4248_0_0t6
private theorem n4248_0_0j7 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t7
private theorem n4248_0_0j8 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t8
private theorem n4248_0_0j9 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4248_0_0v (by simp) n4248_0_0t9
private theorem n4248_0_0j4 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4248_valid endpointValue4249_valid endpointPass4248_4
private theorem n4248_0_0j10 : SpanFeatureComponent (atomOwner ⟨4248,by decide⟩) 127 (⟨133178217,209715200,by decide,by decide⟩ : ℚ) (⟨89895881,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4248_valid endpointValue4249_valid endpointPass4248_10
theorem atomReplay4248 : Numerics.SpanFeatureBounds (atomOwner ⟨4248,by decide⟩) (atomSpan ⟨4248,by decide⟩) (atomLeft ⟨4248,by decide⟩) (atomRight ⟨4248,by decide⟩) := by
  have hs : atomSpan ⟨4248,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4248,by decide⟩ = (⟨133178217,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4248,by decide⟩ = (⟨89895881,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4248_0_0j0
  · exact n4248_0_0j1
  · exact n4248_0_0j2
  · exact n4248_0_0j3
  · exact n4248_0_0j4
  · exact n4248_0_0j5
  · exact n4248_0_0j6
  · exact n4248_0_0j7
  · exact n4248_0_0j8
  · exact n4248_0_0j9
  · exact n4248_0_0j10
private theorem n4249_0_0j0 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t0
private theorem n4249_0_0j1 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t1
private theorem n4249_0_0j2 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t2
private theorem n4249_0_0j3 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t3
private theorem n4249_0_0j5 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t5
private theorem n4249_0_0j6 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4249_0_0v (fun _ => activeSpan127) n4249_0_0t6
private theorem n4249_0_0j7 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t7
private theorem n4249_0_0j8 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t8
private theorem n4249_0_0j9 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4249_0_0v (by simp) n4249_0_0t9
private theorem n4249_0_0j4 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4249_valid endpointValue4250_valid endpointPass4249_4
private theorem n4249_0_0j10 : SpanFeatureComponent (atomOwner ⟨4249,by decide⟩) 127 (⟨89895881,141557760,by decide,by decide⟩ : ℚ) (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4249_valid endpointValue4250_valid endpointPass4249_10
theorem atomReplay4249 : Numerics.SpanFeatureBounds (atomOwner ⟨4249,by decide⟩) (atomSpan ⟨4249,by decide⟩) (atomLeft ⟨4249,by decide⟩) (atomRight ⟨4249,by decide⟩) := by
  have hs : atomSpan ⟨4249,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4249,by decide⟩ = (⟨89895881,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4249,by decide⟩ = (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4249_0_0j0
  · exact n4249_0_0j1
  · exact n4249_0_0j2
  · exact n4249_0_0j3
  · exact n4249_0_0j4
  · exact n4249_0_0j5
  · exact n4249_0_0j6
  · exact n4249_0_0j7
  · exact n4249_0_0j8
  · exact n4249_0_0j9
  · exact n4249_0_0j10
private theorem n4250_0_0j0 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t0
private theorem n4250_0_0j1 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t1
private theorem n4250_0_0j2 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t2
private theorem n4250_0_0j3 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t3
private theorem n4250_0_0j5 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t5
private theorem n4250_0_0j6 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4250_0_0v (fun _ => activeSpan127) n4250_0_0t6
private theorem n4250_0_0j7 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t7
private theorem n4250_0_0j8 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t8
private theorem n4250_0_0j9 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4250_0_0v (by simp) n4250_0_0t9
private theorem n4250_0_0j4 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4250_valid endpointValue4251_valid endpointPass4250_4
private theorem n4250_0_0j10 : SpanFeatureComponent (atomOwner ⟨4250,by decide⟩) 127 (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) (⟨260119,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4250_valid endpointValue4251_valid endpointPass4250_10
theorem atomReplay4250 : Numerics.SpanFeatureBounds (atomOwner ⟨4250,by decide⟩) (atomSpan ⟨4250,by decide⟩) (atomLeft ⟨4250,by decide⟩) (atomRight ⟨4250,by decide⟩) := by
  have hs : atomSpan ⟨4250,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4250,by decide⟩ = (⟨3595859641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4250,by decide⟩ = (⟨260119,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4250_0_0j0
  · exact n4250_0_0j1
  · exact n4250_0_0j2
  · exact n4250_0_0j3
  · exact n4250_0_0j4
  · exact n4250_0_0j5
  · exact n4250_0_0j6
  · exact n4250_0_0j7
  · exact n4250_0_0j8
  · exact n4250_0_0j9
  · exact n4250_0_0j10
private theorem n4251_0_0j0 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t0
private theorem n4251_0_0j1 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t1
private theorem n4251_0_0j2 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t2
private theorem n4251_0_0j3 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t3
private theorem n4251_0_0j5 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t5
private theorem n4251_0_0j6 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4251_0_0v (fun _ => activeSpan127) n4251_0_0t6
private theorem n4251_0_0j7 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t7
private theorem n4251_0_0j8 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t8
private theorem n4251_0_0j9 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4251_0_0v (by simp) n4251_0_0t9
private theorem n4251_0_0j4 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4251_valid endpointValue4252_valid endpointPass4251_4
private theorem n4251_0_0j10 : SpanFeatureComponent (atomOwner ⟨4251,by decide⟩) 127 (⟨260119,409600,by decide,by decide⟩ : ℚ) (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4251_valid endpointValue4252_valid endpointPass4251_10
theorem atomReplay4251 : Numerics.SpanFeatureBounds (atomOwner ⟨4251,by decide⟩) (atomSpan ⟨4251,by decide⟩) (atomLeft ⟨4251,by decide⟩) (atomRight ⟨4251,by decide⟩) := by
  have hs : atomSpan ⟨4251,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4251,by decide⟩ = (⟨260119,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4251,by decide⟩ = (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4251_0_0j0
  · exact n4251_0_0j1
  · exact n4251_0_0j2
  · exact n4251_0_0j3
  · exact n4251_0_0j4
  · exact n4251_0_0j5
  · exact n4251_0_0j6
  · exact n4251_0_0j7
  · exact n4251_0_0j8
  · exact n4251_0_0j9
  · exact n4251_0_0j10
private theorem n4252_0_0j0 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t0
private theorem n4252_0_0j1 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t1
private theorem n4252_0_0j2 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t2
private theorem n4252_0_0j3 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t3
private theorem n4252_0_0j5 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t5
private theorem n4252_0_0j6 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4252_0_0v (fun _ => activeSpan127) n4252_0_0t6
private theorem n4252_0_0j7 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t7
private theorem n4252_0_0j8 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t8
private theorem n4252_0_0j9 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4252_0_0v (by simp) n4252_0_0t9
private theorem n4252_0_0j4 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4252_valid endpointValue4253_valid endpointPass4252_4
private theorem n4252_0_0j10 : SpanFeatureComponent (atomOwner ⟨4252,by decide⟩) 127 (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) (⟨449492363,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4252_valid endpointValue4253_valid endpointPass4252_10
theorem atomReplay4252 : Numerics.SpanFeatureBounds (atomOwner ⟨4252,by decide⟩) (atomSpan ⟨4252,by decide⟩) (atomLeft ⟨4252,by decide⟩) (atomRight ⟨4252,by decide⟩) := by
  have hs : atomSpan ⟨4252,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4252,by decide⟩ = (⟨3595911479,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4252,by decide⟩ = (⟨449492363,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4252_0_0j0
  · exact n4252_0_0j1
  · exact n4252_0_0j2
  · exact n4252_0_0j3
  · exact n4252_0_0j4
  · exact n4252_0_0j5
  · exact n4252_0_0j6
  · exact n4252_0_0j7
  · exact n4252_0_0j8
  · exact n4252_0_0j9
  · exact n4252_0_0j10
private theorem n4253_0_0j0 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t0
private theorem n4253_0_0j1 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t1
private theorem n4253_0_0j2 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t2
private theorem n4253_0_0j3 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t3
private theorem n4253_0_0j5 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t5
private theorem n4253_0_0j6 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4253_0_0v (fun _ => activeSpan127) n4253_0_0t6
private theorem n4253_0_0j7 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t7
private theorem n4253_0_0j8 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t8
private theorem n4253_0_0j9 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4253_0_0v (by simp) n4253_0_0t9
private theorem n4253_0_0j4 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4253_valid endpointValue4254_valid endpointPass4253_4
private theorem n4253_0_0j10 : SpanFeatureComponent (atomOwner ⟨4253,by decide⟩) 127 (⟨449492363,707788800,by decide,by decide⟩ : ℚ) (⟨5327359,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4253_valid endpointValue4254_valid endpointPass4253_10
theorem atomReplay4253 : Numerics.SpanFeatureBounds (atomOwner ⟨4253,by decide⟩) (atomSpan ⟨4253,by decide⟩) (atomLeft ⟨4253,by decide⟩) (atomRight ⟨4253,by decide⟩) := by
  have hs : atomSpan ⟨4253,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4253,by decide⟩ = (⟨449492363,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4253,by decide⟩ = (⟨5327359,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4253_0_0j0
  · exact n4253_0_0j1
  · exact n4253_0_0j2
  · exact n4253_0_0j3
  · exact n4253_0_0j4
  · exact n4253_0_0j5
  · exact n4253_0_0j6
  · exact n4253_0_0j7
  · exact n4253_0_0j8
  · exact n4253_0_0j9
  · exact n4253_0_0j10
private theorem n4254_0_0j0 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t0
private theorem n4254_0_0j1 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t1
private theorem n4254_0_0j2 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t2
private theorem n4254_0_0j3 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t3
private theorem n4254_0_0j5 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t5
private theorem n4254_0_0j6 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4254_0_0v (fun _ => activeSpan127) n4254_0_0t6
private theorem n4254_0_0j7 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t7
private theorem n4254_0_0j8 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t8
private theorem n4254_0_0j9 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4254_0_0v (by simp) n4254_0_0t9
private theorem n4254_0_0j4 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4254_valid endpointValue4255_valid endpointPass4254_4
private theorem n4254_0_0j10 : SpanFeatureComponent (atomOwner ⟨4254,by decide⟩) 127 (⟨5327359,8388608,by decide,by decide⟩ : ℚ) (⟨56187449,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4254_valid endpointValue4255_valid endpointPass4254_10
theorem atomReplay4254 : Numerics.SpanFeatureBounds (atomOwner ⟨4254,by decide⟩) (atomSpan ⟨4254,by decide⟩) (atomLeft ⟨4254,by decide⟩) (atomRight ⟨4254,by decide⟩) := by
  have hs : atomSpan ⟨4254,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4254,by decide⟩ = (⟨5327359,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4254,by decide⟩ = (⟨56187449,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4254_0_0j0
  · exact n4254_0_0j1
  · exact n4254_0_0j2
  · exact n4254_0_0j3
  · exact n4254_0_0j4
  · exact n4254_0_0j5
  · exact n4254_0_0j6
  · exact n4254_0_0j7
  · exact n4254_0_0j8
  · exact n4254_0_0j9
  · exact n4254_0_0j10
private theorem n4255_0_0j0 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t0
private theorem n4255_0_0j1 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t1
private theorem n4255_0_0j2 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t2
private theorem n4255_0_0j3 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t3
private theorem n4255_0_0j5 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t5
private theorem n4255_0_0j6 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4255_0_0v (fun _ => activeSpan127) n4255_0_0t6
private theorem n4255_0_0j7 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t7
private theorem n4255_0_0j8 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t8
private theorem n4255_0_0j9 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4255_0_0v (by simp) n4255_0_0t9
private theorem n4255_0_0j4 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4255_valid endpointValue4256_valid endpointPass4255_4
private theorem n4255_0_0j10 : SpanFeatureComponent (atomOwner ⟨4255,by decide⟩) 127 (⟨56187449,88473600,by decide,by decide⟩ : ℚ) (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4255_valid endpointValue4256_valid endpointPass4255_10
theorem atomReplay4255 : Numerics.SpanFeatureBounds (atomOwner ⟨4255,by decide⟩) (atomSpan ⟨4255,by decide⟩) (atomLeft ⟨4255,by decide⟩) (atomRight ⟨4255,by decide⟩) := by
  have hs : atomSpan ⟨4255,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4255,by decide⟩ = (⟨56187449,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4255,by decide⟩ = (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4255_0_0j0
  · exact n4255_0_0j1
  · exact n4255_0_0j2
  · exact n4255_0_0j3
  · exact n4255_0_0j4
  · exact n4255_0_0j5
  · exact n4255_0_0j6
  · exact n4255_0_0j7
  · exact n4255_0_0j8
  · exact n4255_0_0j9
  · exact n4255_0_0j10

theorem replayPart132 : CoversIndices AtomReplayed 4224 4256 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4224 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4224
  · intro h
    exact atomReplay4225
  · intro h
    exact atomReplay4226
  · intro h
    exact atomReplay4227
  · intro h
    exact atomReplay4228
  · intro h
    exact atomReplay4229
  · intro h
    exact atomReplay4230
  · intro h
    exact atomReplay4231
  · intro h
    exact atomReplay4232
  · intro h
    exact atomReplay4233
  · intro h
    exact atomReplay4234
  · intro h
    exact atomReplay4235
  · intro h
    exact atomReplay4236
  · intro h
    exact atomReplay4237
  · intro h
    exact atomReplay4238
  · intro h
    exact atomReplay4239
  · intro h
    exact atomReplay4240
  · intro h
    exact atomReplay4241
  · intro h
    exact atomReplay4242
  · intro h
    exact atomReplay4243
  · intro h
    exact atomReplay4244
  · intro h
    exact atomReplay4245
  · intro h
    exact atomReplay4246
  · intro h
    exact atomReplay4247
  · intro h
    exact atomReplay4248
  · intro h
    exact atomReplay4249
  · intro h
    exact atomReplay4250
  · intro h
    exact atomReplay4251
  · intro h
    exact atomReplay4252
  · intro h
    exact atomReplay4253
  · intro h
    exact atomReplay4254
  · intro h
    exact atomReplay4255
end Frankl.CertificateFeature
