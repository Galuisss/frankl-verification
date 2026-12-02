import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part288
import Frankl.CertificateFeatureReplay.Part286
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9216_0_0j0 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t0
private theorem n9216_0_0j1 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t1
private theorem n9216_0_0j2 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t2
private theorem n9216_0_0j3 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t3
private theorem n9216_0_0j5 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t5
private theorem n9216_0_0j6 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9216_0_0v (fun _ => activeSpan135) n9216_0_0t6
private theorem n9216_0_0j7 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t7
private theorem n9216_0_0j8 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t8
private theorem n9216_0_0j9 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9216_0_0v (by simp) n9216_0_0t9
private theorem n9216_0_0j4 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9216_valid endpointValue9217_valid endpointPass9216_4
private theorem n9216_0_0j10 : SpanFeatureComponent (atomOwner ⟨9216,by decide⟩) 135 (⟨2213849,3276800,by decide,by decide⟩ : ℚ) (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9216_valid endpointValue9217_valid endpointPass9216_10
theorem atomReplay9216 : Numerics.SpanFeatureBounds (atomOwner ⟨9216,by decide⟩) (atomSpan ⟨9216,by decide⟩) (atomLeft ⟨9216,by decide⟩) (atomRight ⟨9216,by decide⟩) := by
  have hs : atomSpan ⟨9216,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9216,by decide⟩ = (⟨2213849,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9216,by decide⟩ = (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9216_0_0j0
  · exact n9216_0_0j1
  · exact n9216_0_0j2
  · exact n9216_0_0j3
  · exact n9216_0_0j4
  · exact n9216_0_0j5
  · exact n9216_0_0j6
  · exact n9216_0_0j7
  · exact n9216_0_0j8
  · exact n9216_0_0j9
  · exact n9216_0_0j10
private theorem n9217_0_0j0 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t0
private theorem n9217_0_0j1 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t1
private theorem n9217_0_0j2 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t2
private theorem n9217_0_0j3 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t3
private theorem n9217_0_0j5 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t5
private theorem n9217_0_0j6 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9217_0_0v (fun _ => activeSpan135) n9217_0_0t6
private theorem n9217_0_0j7 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t7
private theorem n9217_0_0j8 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t8
private theorem n9217_0_0j9 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9217_0_0v (by simp) n9217_0_0t9
private theorem n9217_0_0j4 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9217_valid endpointValue9218_valid endpointPass9217_4
private theorem n9217_0_0j10 : SpanFeatureComponent (atomOwner ⟨9217,by decide⟩) 135 (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) (⟨95642089,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9217_valid endpointValue9218_valid endpointPass9217_10
theorem atomReplay9217 : Numerics.SpanFeatureBounds (atomOwner ⟨9217,by decide⟩) (atomSpan ⟨9217,by decide⟩) (atomLeft ⟨9217,by decide⟩) (atomRight ⟨9217,by decide⟩) := by
  have hs : atomSpan ⟨9217,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9217,by decide⟩ = (⟨765121399,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9217,by decide⟩ = (⟨95642089,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9217_0_0j0
  · exact n9217_0_0j1
  · exact n9217_0_0j2
  · exact n9217_0_0j3
  · exact n9217_0_0j4
  · exact n9217_0_0j5
  · exact n9217_0_0j6
  · exact n9217_0_0j7
  · exact n9217_0_0j8
  · exact n9217_0_0j9
  · exact n9217_0_0j10
private theorem n9218_0_0j0 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t0
private theorem n9218_0_0j1 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t1
private theorem n9218_0_0j2 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t2
private theorem n9218_0_0j3 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t3
private theorem n9218_0_0j5 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t5
private theorem n9218_0_0j6 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9218_0_0v (fun _ => activeSpan135) n9218_0_0t6
private theorem n9218_0_0j7 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t7
private theorem n9218_0_0j8 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t8
private theorem n9218_0_0j9 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9218_0_0v (by simp) n9218_0_0t9
private theorem n9218_0_0j4 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9218_valid endpointValue9219_valid endpointPass9218_4
private theorem n9218_0_0j10 : SpanFeatureComponent (atomOwner ⟨9218,by decide⟩) 135 (⟨95642089,141557760,by decide,by decide⟩ : ℚ) (⟨141694843,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9218_valid endpointValue9219_valid endpointPass9218_10
theorem atomReplay9218 : Numerics.SpanFeatureBounds (atomOwner ⟨9218,by decide⟩) (atomSpan ⟨9218,by decide⟩) (atomLeft ⟨9218,by decide⟩) (atomRight ⟨9218,by decide⟩) := by
  have hs : atomSpan ⟨9218,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9218,by decide⟩ = (⟨95642089,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9218,by decide⟩ = (⟨141694843,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9218_0_0j0
  · exact n9218_0_0j1
  · exact n9218_0_0j2
  · exact n9218_0_0j3
  · exact n9218_0_0j4
  · exact n9218_0_0j5
  · exact n9218_0_0j6
  · exact n9218_0_0j7
  · exact n9218_0_0j8
  · exact n9218_0_0j9
  · exact n9218_0_0j10
private theorem n9219_0_0j0 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t0
private theorem n9219_0_0j1 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t1
private theorem n9219_0_0j2 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t2
private theorem n9219_0_0j3 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t3
private theorem n9219_0_0j5 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t5
private theorem n9219_0_0j6 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9219_0_0v (fun _ => activeSpan135) n9219_0_0t6
private theorem n9219_0_0j7 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t7
private theorem n9219_0_0j8 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t8
private theorem n9219_0_0j9 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9219_0_0v (by simp) n9219_0_0t9
private theorem n9219_0_0j4 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9219_valid endpointValue9220_valid endpointPass9219_4
private theorem n9219_0_0j10 : SpanFeatureComponent (atomOwner ⟨9219,by decide⟩) 135 (⟨141694843,209715200,by decide,by decide⟩ : ℚ) (⟨7472341,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9219_valid endpointValue9220_valid endpointPass9219_10
theorem atomReplay9219 : Numerics.SpanFeatureBounds (atomOwner ⟨9219,by decide⟩) (atomSpan ⟨9219,by decide⟩) (atomLeft ⟨9219,by decide⟩) (atomRight ⟨9219,by decide⟩) := by
  have hs : atomSpan ⟨9219,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9219,by decide⟩ = (⟨141694843,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9219,by decide⟩ = (⟨7472341,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9219_0_0j0
  · exact n9219_0_0j1
  · exact n9219_0_0j2
  · exact n9219_0_0j3
  · exact n9219_0_0j4
  · exact n9219_0_0j5
  · exact n9219_0_0j6
  · exact n9219_0_0j7
  · exact n9219_0_0j8
  · exact n9219_0_0j9
  · exact n9219_0_0j10
private theorem n9220_0_0j0 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t0
private theorem n9220_0_0j1 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t1
private theorem n9220_0_0j2 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t2
private theorem n9220_0_0j3 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t3
private theorem n9220_0_0j5 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t5
private theorem n9220_0_0j6 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9220_0_0v (fun _ => activeSpan135) n9220_0_0t6
private theorem n9220_0_0j7 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t7
private theorem n9220_0_0j8 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t8
private theorem n9220_0_0j9 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9220_0_0v (by simp) n9220_0_0t9
private theorem n9220_0_0j4 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9220_valid endpointValue9221_valid endpointPass9220_4
private theorem n9220_0_0j10 : SpanFeatureComponent (atomOwner ⟨9220,by decide⟩) 135 (⟨7472341,11059200,by decide,by decide⟩ : ℚ) (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9220_valid endpointValue9221_valid endpointPass9220_10
theorem atomReplay9220 : Numerics.SpanFeatureBounds (atomOwner ⟨9220,by decide⟩) (atomSpan ⟨9220,by decide⟩) (atomLeft ⟨9220,by decide⟩) (atomRight ⟨9220,by decide⟩) := by
  have hs : atomSpan ⟨9220,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9220,by decide⟩ = (⟨7472341,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9220,by decide⟩ = (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9220_0_0j0
  · exact n9220_0_0j1
  · exact n9220_0_0j2
  · exact n9220_0_0j3
  · exact n9220_0_0j4
  · exact n9220_0_0j5
  · exact n9220_0_0j6
  · exact n9220_0_0j7
  · exact n9220_0_0j8
  · exact n9220_0_0j9
  · exact n9220_0_0j10
private theorem n9221_0_0j0 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t0
private theorem n9221_0_0j1 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t1
private theorem n9221_0_0j2 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t2
private theorem n9221_0_0j3 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t3
private theorem n9221_0_0j5 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t5
private theorem n9221_0_0j6 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9221_0_0v (fun _ => activeSpan135) n9221_0_0t6
private theorem n9221_0_0j7 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t7
private theorem n9221_0_0j8 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t8
private theorem n9221_0_0j9 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9221_0_0v (by simp) n9221_0_0t9
private theorem n9221_0_0j4 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9221_valid endpointValue9222_valid endpointPass9221_4
private theorem n9221_0_0j10 : SpanFeatureComponent (atomOwner ⟨9221,by decide⟩) 135 (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) (⟨3542589,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9221_valid endpointValue9222_valid endpointPass9221_10
theorem atomReplay9221 : Numerics.SpanFeatureBounds (atomOwner ⟨9221,by decide⟩) (atomSpan ⟨9221,by decide⟩) (atomLeft ⟨9221,by decide⟩) (atomRight ⟨9221,by decide⟩) := by
  have hs : atomSpan ⟨9221,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9221,by decide⟩ = (⟨3825917047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9221,by decide⟩ = (⟨3542589,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9221_0_0j0
  · exact n9221_0_0j1
  · exact n9221_0_0j2
  · exact n9221_0_0j3
  · exact n9221_0_0j4
  · exact n9221_0_0j5
  · exact n9221_0_0j6
  · exact n9221_0_0j7
  · exact n9221_0_0j8
  · exact n9221_0_0j9
  · exact n9221_0_0j10
private theorem n9222_0_0j0 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t0
private theorem n9222_0_0j1 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t1
private theorem n9222_0_0j2 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t2
private theorem n9222_0_0j3 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t3
private theorem n9222_0_0j5 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t5
private theorem n9222_0_0j6 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9222_0_0v (fun _ => activeSpan135) n9222_0_0t6
private theorem n9222_0_0j7 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t7
private theorem n9222_0_0j8 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t8
private theorem n9222_0_0j9 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9222_0_0v (by simp) n9222_0_0t9
private theorem n9222_0_0j4 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9222_valid endpointValue9223_valid endpointPass9222_4
private theorem n9222_0_0j10 : SpanFeatureComponent (atomOwner ⟨9222,by decide⟩) 135 (⟨3542589,5242880,by decide,by decide⟩ : ℚ) (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9222_valid endpointValue9223_valid endpointPass9222_10
theorem atomReplay9222 : Numerics.SpanFeatureBounds (atomOwner ⟨9222,by decide⟩) (atomSpan ⟨9222,by decide⟩) (atomLeft ⟨9222,by decide⟩) (atomRight ⟨9222,by decide⟩) := by
  have hs : atomSpan ⟨9222,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9222,by decide⟩ = (⟨3542589,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9222,by decide⟩ = (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9222_0_0j0
  · exact n9222_0_0j1
  · exact n9222_0_0j2
  · exact n9222_0_0j3
  · exact n9222_0_0j4
  · exact n9222_0_0j5
  · exact n9222_0_0j6
  · exact n9222_0_0j7
  · exact n9222_0_0j8
  · exact n9222_0_0j9
  · exact n9222_0_0j10
private theorem n9223_0_0j0 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t0
private theorem n9223_0_0j1 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t1
private theorem n9223_0_0j2 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t2
private theorem n9223_0_0j3 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t3
private theorem n9223_0_0j5 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t5
private theorem n9223_0_0j6 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9223_0_0v (fun _ => activeSpan135) n9223_0_0t6
private theorem n9223_0_0j7 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t7
private theorem n9223_0_0j8 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t8
private theorem n9223_0_0j9 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9223_0_0v (by simp) n9223_0_0t9
private theorem n9223_0_0j4 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9223_valid endpointValue9224_valid endpointPass9223_4
private theorem n9223_0_0j10 : SpanFeatureComponent (atomOwner ⟨9223,by decide⟩) 135 (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) (⟨59783689,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9223_valid endpointValue9224_valid endpointPass9223_10
theorem atomReplay9223 : Numerics.SpanFeatureBounds (atomOwner ⟨9223,by decide⟩) (atomSpan ⟨9223,by decide⟩) (atomLeft ⟨9223,by decide⟩) (atomRight ⟨9223,by decide⟩) := by
  have hs : atomSpan ⟨9223,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9223,by decide⟩ = (⟨765215161,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9223,by decide⟩ = (⟨59783689,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9223_0_0j0
  · exact n9223_0_0j1
  · exact n9223_0_0j2
  · exact n9223_0_0j3
  · exact n9223_0_0j4
  · exact n9223_0_0j5
  · exact n9223_0_0j6
  · exact n9223_0_0j7
  · exact n9223_0_0j8
  · exact n9223_0_0j9
  · exact n9223_0_0j10
private theorem n9224_0_0j0 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t0
private theorem n9224_0_0j1 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t1
private theorem n9224_0_0j2 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t2
private theorem n9224_0_0j3 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t3
private theorem n9224_0_0j5 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t5
private theorem n9224_0_0j6 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9224_0_0v (fun _ => activeSpan135) n9224_0_0t6
private theorem n9224_0_0j7 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t7
private theorem n9224_0_0j8 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t8
private theorem n9224_0_0j9 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9224_0_0v (by simp) n9224_0_0t9
private theorem n9224_0_0j4 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9224_valid endpointValue9225_valid endpointPass9224_4
private theorem n9224_0_0j10 : SpanFeatureComponent (atomOwner ⟨9224,by decide⟩) 135 (⟨59783689,88473600,by decide,by decide⟩ : ℚ) (⟨141712481,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9224_valid endpointValue9225_valid endpointPass9224_10
theorem atomReplay9224 : Numerics.SpanFeatureBounds (atomOwner ⟨9224,by decide⟩) (atomSpan ⟨9224,by decide⟩) (atomLeft ⟨9224,by decide⟩) (atomRight ⟨9224,by decide⟩) := by
  have hs : atomSpan ⟨9224,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9224,by decide⟩ = (⟨59783689,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9224,by decide⟩ = (⟨141712481,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9224_0_0j0
  · exact n9224_0_0j1
  · exact n9224_0_0j2
  · exact n9224_0_0j3
  · exact n9224_0_0j4
  · exact n9224_0_0j5
  · exact n9224_0_0j6
  · exact n9224_0_0j7
  · exact n9224_0_0j8
  · exact n9224_0_0j9
  · exact n9224_0_0j10
private theorem n9225_0_0j0 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t0
private theorem n9225_0_0j1 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t1
private theorem n9225_0_0j2 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t2
private theorem n9225_0_0j3 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t3
private theorem n9225_0_0j5 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t5
private theorem n9225_0_0j6 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9225_0_0v (fun _ => activeSpan135) n9225_0_0t6
private theorem n9225_0_0j7 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t7
private theorem n9225_0_0j8 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t8
private theorem n9225_0_0j9 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9225_0_0v (by simp) n9225_0_0t9
private theorem n9225_0_0j4 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9225_valid endpointValue9226_valid endpointPass9225_4
private theorem n9225_0_0j10 : SpanFeatureComponent (atomOwner ⟨9225,by decide⟩) 135 (⟨141712481,209715200,by decide,by decide⟩ : ℚ) (⟨478289809,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9225_valid endpointValue9226_valid endpointPass9225_10
theorem atomReplay9225 : Numerics.SpanFeatureBounds (atomOwner ⟨9225,by decide⟩) (atomSpan ⟨9225,by decide⟩) (atomLeft ⟨9225,by decide⟩) (atomRight ⟨9225,by decide⟩) := by
  have hs : atomSpan ⟨9225,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9225,by decide⟩ = (⟨141712481,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9225,by decide⟩ = (⟨478289809,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9225_0_0j0
  · exact n9225_0_0j1
  · exact n9225_0_0j2
  · exact n9225_0_0j3
  · exact n9225_0_0j4
  · exact n9225_0_0j5
  · exact n9225_0_0j6
  · exact n9225_0_0j7
  · exact n9225_0_0j8
  · exact n9225_0_0j9
  · exact n9225_0_0j10
private theorem n9226_0_0j0 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t0
private theorem n9226_0_0j1 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t1
private theorem n9226_0_0j2 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t2
private theorem n9226_0_0j3 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t3
private theorem n9226_0_0j5 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t5
private theorem n9226_0_0j6 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9226_0_0v (fun _ => activeSpan135) n9226_0_0t6
private theorem n9226_0_0j7 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t7
private theorem n9226_0_0j8 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t8
private theorem n9226_0_0j9 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9226_0_0v (by simp) n9226_0_0t9
private theorem n9226_0_0j4 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9226_valid endpointValue9227_valid endpointPass9226_4
private theorem n9226_0_0j10 : SpanFeatureComponent (atomOwner ⟨9226,by decide⟩) 135 (⟨478289809,707788800,by decide,by decide⟩ : ℚ) (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9226_valid endpointValue9227_valid endpointPass9226_10
theorem atomReplay9226 : Numerics.SpanFeatureBounds (atomOwner ⟨9226,by decide⟩) (atomSpan ⟨9226,by decide⟩) (atomLeft ⟨9226,by decide⟩) (atomRight ⟨9226,by decide⟩) := by
  have hs : atomSpan ⟨9226,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9226,by decide⟩ = (⟨478289809,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9226,by decide⟩ = (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9226_0_0j0
  · exact n9226_0_0j1
  · exact n9226_0_0j2
  · exact n9226_0_0j3
  · exact n9226_0_0j4
  · exact n9226_0_0j5
  · exact n9226_0_0j6
  · exact n9226_0_0j7
  · exact n9226_0_0j8
  · exact n9226_0_0j9
  · exact n9226_0_0j10
private theorem n9227_0_0j0 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t0
private theorem n9227_0_0j1 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t1
private theorem n9227_0_0j2 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t2
private theorem n9227_0_0j3 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t3
private theorem n9227_0_0j5 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t5
private theorem n9227_0_0j6 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9227_0_0v (fun _ => activeSpan135) n9227_0_0t6
private theorem n9227_0_0j7 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t7
private theorem n9227_0_0j8 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t8
private theorem n9227_0_0j9 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9227_0_0v (by simp) n9227_0_0t9
private theorem n9227_0_0j4 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9227_valid endpointValue9228_valid endpointPass9227_4
private theorem n9227_0_0j10 : SpanFeatureComponent (atomOwner ⟨9227,by decide⟩) 135 (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) (⟨173,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9227_valid endpointValue9228_valid endpointPass9227_10
theorem atomReplay9227 : Numerics.SpanFeatureBounds (atomOwner ⟨9227,by decide⟩) (atomSpan ⟨9227,by decide⟩) (atomLeft ⟨9227,by decide⟩) (atomRight ⟨9227,by decide⟩) := by
  have hs : atomSpan ⟨9227,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9227,by decide⟩ = (⟨765280109,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9227,by decide⟩ = (⟨173,256,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9227_0_0j0
  · exact n9227_0_0j1
  · exact n9227_0_0j2
  · exact n9227_0_0j3
  · exact n9227_0_0j4
  · exact n9227_0_0j5
  · exact n9227_0_0j6
  · exact n9227_0_0j7
  · exact n9227_0_0j8
  · exact n9227_0_0j9
  · exact n9227_0_0j10
private theorem n9228_0_0j0 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t0
private theorem n9228_0_0j1 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t1
private theorem n9228_0_0j2 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t2
private theorem n9228_0_0j3 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t3
private theorem n9228_0_0j5 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t5
private theorem n9228_0_0j6 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9228_0_0v (fun _ => activeSpan135) n9228_0_0t6
private theorem n9228_0_0j7 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t7
private theorem n9228_0_0j8 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t8
private theorem n9228_0_0j9 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9228_0_0v (by simp) n9228_0_0t9
private theorem n9228_0_0j4 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9228_valid endpointValue9229_valid endpointPass9228_4
private theorem n9228_0_0j10 : SpanFeatureComponent (atomOwner ⟨9228,by decide⟩) 135 (⟨173,256,by decide,by decide⟩ : ℚ) (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9228_valid endpointValue9229_valid endpointPass9228_10
theorem atomReplay9228 : Numerics.SpanFeatureBounds (atomOwner ⟨9228,by decide⟩) (atomSpan ⟨9228,by decide⟩) (atomLeft ⟨9228,by decide⟩) (atomRight ⟨9228,by decide⟩) := by
  have hs : atomSpan ⟨9228,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9228,by decide⟩ = (⟨173,256,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9228,by decide⟩ = (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9228_0_0j0
  · exact n9228_0_0j1
  · exact n9228_0_0j2
  · exact n9228_0_0j3
  · exact n9228_0_0j4
  · exact n9228_0_0j5
  · exact n9228_0_0j6
  · exact n9228_0_0j7
  · exact n9228_0_0j8
  · exact n9228_0_0j9
  · exact n9228_0_0j10
private theorem n9229_0_0j0 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t0
private theorem n9229_0_0j1 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t1
private theorem n9229_0_0j2 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t2
private theorem n9229_0_0j3 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t3
private theorem n9229_0_0j5 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t5
private theorem n9229_0_0j6 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9229_0_0v (fun _ => activeSpan135) n9229_0_0t6
private theorem n9229_0_0j7 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t7
private theorem n9229_0_0j8 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t8
private theorem n9229_0_0j9 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9229_0_0v (by simp) n9229_0_0t9
private theorem n9229_0_0j4 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9229_valid endpointValue9230_valid endpointPass9229_4
private theorem n9229_0_0j10 : SpanFeatureComponent (atomOwner ⟨9229,by decide⟩) 135 (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) (⟨478331279,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9229_valid endpointValue9230_valid endpointPass9229_10
theorem atomReplay9229 : Numerics.SpanFeatureBounds (atomOwner ⟨9229,by decide⟩) (atomSpan ⟨9229,by decide⟩) (atomLeft ⟨9229,by decide⟩) (atomRight ⟨9229,by decide⟩) := by
  have hs : atomSpan ⟨9229,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9229,by decide⟩ = (⟨3826566431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9229,by decide⟩ = (⟨478331279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9229_0_0j0
  · exact n9229_0_0j1
  · exact n9229_0_0j2
  · exact n9229_0_0j3
  · exact n9229_0_0j4
  · exact n9229_0_0j5
  · exact n9229_0_0j6
  · exact n9229_0_0j7
  · exact n9229_0_0j8
  · exact n9229_0_0j9
  · exact n9229_0_0j10
private theorem n9230_0_0j0 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t0
private theorem n9230_0_0j1 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t1
private theorem n9230_0_0j2 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t2
private theorem n9230_0_0j3 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t3
private theorem n9230_0_0j5 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t5
private theorem n9230_0_0j6 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9230_0_0v (fun _ => activeSpan135) n9230_0_0t6
private theorem n9230_0_0j7 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t7
private theorem n9230_0_0j8 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t8
private theorem n9230_0_0j9 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9230_0_0v (by simp) n9230_0_0t9
private theorem n9230_0_0j4 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9230_valid endpointValue9231_valid endpointPass9230_4
private theorem n9230_0_0j10 : SpanFeatureComponent (atomOwner ⟨9230,by decide⟩) 135 (⟨478331279,707788800,by decide,by decide⟩ : ℚ) (⟨141730911,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9230_valid endpointValue9231_valid endpointPass9230_10
theorem atomReplay9230 : Numerics.SpanFeatureBounds (atomOwner ⟨9230,by decide⟩) (atomSpan ⟨9230,by decide⟩) (atomLeft ⟨9230,by decide⟩) (atomRight ⟨9230,by decide⟩) := by
  have hs : atomSpan ⟨9230,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9230,by decide⟩ = (⟨478331279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9230,by decide⟩ = (⟨141730911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9230_0_0j0
  · exact n9230_0_0j1
  · exact n9230_0_0j2
  · exact n9230_0_0j3
  · exact n9230_0_0j4
  · exact n9230_0_0j5
  · exact n9230_0_0j6
  · exact n9230_0_0j7
  · exact n9230_0_0j8
  · exact n9230_0_0j9
  · exact n9230_0_0j10
private theorem n9231_0_0j0 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t0
private theorem n9231_0_0j1 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t1
private theorem n9231_0_0j2 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t2
private theorem n9231_0_0j3 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t3
private theorem n9231_0_0j5 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t5
private theorem n9231_0_0j6 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9231_0_0v (fun _ => activeSpan135) n9231_0_0t6
private theorem n9231_0_0j7 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t7
private theorem n9231_0_0j8 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t8
private theorem n9231_0_0j9 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9231_0_0v (by simp) n9231_0_0t9
private theorem n9231_0_0j4 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9231_valid endpointValue9232_valid endpointPass9231_4
private theorem n9231_0_0j10 : SpanFeatureComponent (atomOwner ⟨9231,by decide⟩) 135 (⟨141730911,209715200,by decide,by decide⟩ : ℚ) (⟨11958811,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9231_valid endpointValue9232_valid endpointPass9231_10
theorem atomReplay9231 : Numerics.SpanFeatureBounds (atomOwner ⟨9231,by decide⟩) (atomSpan ⟨9231,by decide⟩) (atomLeft ⟨9231,by decide⟩) (atomRight ⟨9231,by decide⟩) := by
  have hs : atomSpan ⟨9231,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9231,by decide⟩ = (⟨141730911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9231,by decide⟩ = (⟨11958811,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9231_0_0j0
  · exact n9231_0_0j1
  · exact n9231_0_0j2
  · exact n9231_0_0j3
  · exact n9231_0_0j4
  · exact n9231_0_0j5
  · exact n9231_0_0j6
  · exact n9231_0_0j7
  · exact n9231_0_0j8
  · exact n9231_0_0j9
  · exact n9231_0_0j10
private theorem n9232_0_0j0 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t0
private theorem n9232_0_0j1 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t1
private theorem n9232_0_0j2 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t2
private theorem n9232_0_0j3 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t3
private theorem n9232_0_0j5 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t5
private theorem n9232_0_0j6 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9232_0_0v (fun _ => activeSpan135) n9232_0_0t6
private theorem n9232_0_0j7 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t7
private theorem n9232_0_0j8 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t8
private theorem n9232_0_0j9 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9232_0_0v (by simp) n9232_0_0t9
private theorem n9232_0_0j4 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9232_valid endpointValue9233_valid endpointPass9232_4
private theorem n9232_0_0j10 : SpanFeatureComponent (atomOwner ⟨9232,by decide⟩) 135 (⟨11958811,17694720,by decide,by decide⟩ : ℚ) (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9232_valid endpointValue9233_valid endpointPass9232_10
theorem atomReplay9232 : Numerics.SpanFeatureBounds (atomOwner ⟨9232,by decide⟩) (atomSpan ⟨9232,by decide⟩) (atomLeft ⟨9232,by decide⟩) (atomRight ⟨9232,by decide⟩) := by
  have hs : atomSpan ⟨9232,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9232,by decide⟩ = (⟨11958811,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9232,by decide⟩ = (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9232_0_0j0
  · exact n9232_0_0j1
  · exact n9232_0_0j2
  · exact n9232_0_0j3
  · exact n9232_0_0j4
  · exact n9232_0_0j5
  · exact n9232_0_0j6
  · exact n9232_0_0j7
  · exact n9232_0_0j8
  · exact n9232_0_0j9
  · exact n9232_0_0j10
private theorem n9233_0_0j0 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t0
private theorem n9233_0_0j1 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t1
private theorem n9233_0_0j2 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t2
private theorem n9233_0_0j3 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t3
private theorem n9233_0_0j5 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t5
private theorem n9233_0_0j6 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9233_0_0v (fun _ => activeSpan135) n9233_0_0t6
private theorem n9233_0_0j7 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t7
private theorem n9233_0_0j8 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t8
private theorem n9233_0_0j9 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9233_0_0v (by simp) n9233_0_0t9
private theorem n9233_0_0j4 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9233_valid endpointValue9234_valid endpointPass9233_4
private theorem n9233_0_0j10 : SpanFeatureComponent (atomOwner ⟨9233,by decide⟩) 135 (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) (⟨17717551,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9233_valid endpointValue9234_valid endpointPass9233_10
theorem atomReplay9233 : Numerics.SpanFeatureBounds (atomOwner ⟨9233,by decide⟩) (atomSpan ⟨9233,by decide⟩) (atomLeft ⟨9233,by decide⟩) (atomRight ⟨9233,by decide⟩) := by
  have hs : atomSpan ⟨9233,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9233,by decide⟩ = (⟨765380999,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9233,by decide⟩ = (⟨17717551,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9233_0_0j0
  · exact n9233_0_0j1
  · exact n9233_0_0j2
  · exact n9233_0_0j3
  · exact n9233_0_0j4
  · exact n9233_0_0j5
  · exact n9233_0_0j6
  · exact n9233_0_0j7
  · exact n9233_0_0j8
  · exact n9233_0_0j9
  · exact n9233_0_0j10
private theorem n9234_0_0j0 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t0
private theorem n9234_0_0j1 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t1
private theorem n9234_0_0j2 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t2
private theorem n9234_0_0j3 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t3
private theorem n9234_0_0j5 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t5
private theorem n9234_0_0j6 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9234_0_0v (fun _ => activeSpan135) n9234_0_0t6
private theorem n9234_0_0j7 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t7
private theorem n9234_0_0j8 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t8
private theorem n9234_0_0j9 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9234_0_0v (by simp) n9234_0_0t9
private theorem n9234_0_0j4 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9234_valid endpointValue9235_valid endpointPass9234_4
private theorem n9234_0_0j10 : SpanFeatureComponent (atomOwner ⟨9234,by decide⟩) 135 (⟨17717551,26214400,by decide,by decide⟩ : ℚ) (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9234_valid endpointValue9235_valid endpointPass9234_10
theorem atomReplay9234 : Numerics.SpanFeatureBounds (atomOwner ⟨9234,by decide⟩) (atomSpan ⟨9234,by decide⟩) (atomLeft ⟨9234,by decide⟩) (atomRight ⟨9234,by decide⟩) := by
  have hs : atomSpan ⟨9234,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9234,by decide⟩ = (⟨17717551,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9234,by decide⟩ = (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9234_0_0j0
  · exact n9234_0_0j1
  · exact n9234_0_0j2
  · exact n9234_0_0j3
  · exact n9234_0_0j4
  · exact n9234_0_0j5
  · exact n9234_0_0j6
  · exact n9234_0_0j7
  · exact n9234_0_0j8
  · exact n9234_0_0j9
  · exact n9234_0_0j10
private theorem n9235_0_0j0 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t0
private theorem n9235_0_0j1 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t1
private theorem n9235_0_0j2 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t2
private theorem n9235_0_0j3 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t3
private theorem n9235_0_0j5 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t5
private theorem n9235_0_0j6 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9235_0_0v (fun _ => activeSpan135) n9235_0_0t6
private theorem n9235_0_0j7 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t7
private theorem n9235_0_0j8 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t8
private theorem n9235_0_0j9 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9235_0_0v (by simp) n9235_0_0t9
private theorem n9235_0_0j4 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9235_valid endpointValue9236_valid endpointPass9235_4
private theorem n9235_0_0j10 : SpanFeatureComponent (atomOwner ⟨9235,by decide⟩) 135 (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) (⟨7474931,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9235_valid endpointValue9236_valid endpointPass9235_10
theorem atomReplay9235 : Numerics.SpanFeatureBounds (atomOwner ⟨9235,by decide⟩) (atomSpan ⟨9235,by decide⟩) (atomLeft ⟨9235,by decide⟩) (atomRight ⟨9235,by decide⟩) := by
  have hs : atomSpan ⟨9235,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9235,by decide⟩ = (⟨3827077577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9235,by decide⟩ = (⟨7474931,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9235_0_0j0
  · exact n9235_0_0j1
  · exact n9235_0_0j2
  · exact n9235_0_0j3
  · exact n9235_0_0j4
  · exact n9235_0_0j5
  · exact n9235_0_0j6
  · exact n9235_0_0j7
  · exact n9235_0_0j8
  · exact n9235_0_0j9
  · exact n9235_0_0j10
private theorem n9236_0_0j0 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t0
private theorem n9236_0_0j1 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t1
private theorem n9236_0_0j2 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t2
private theorem n9236_0_0j3 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t3
private theorem n9236_0_0j5 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t5
private theorem n9236_0_0j6 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9236_0_0v (fun _ => activeSpan135) n9236_0_0t6
private theorem n9236_0_0j7 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t7
private theorem n9236_0_0j8 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t8
private theorem n9236_0_0j9 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9236_0_0v (by simp) n9236_0_0t9
private theorem n9236_0_0j4 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9236_valid endpointValue9237_valid endpointPass9236_4
private theorem n9236_0_0j10 : SpanFeatureComponent (atomOwner ⟨9236,by decide⟩) 135 (⟨7474931,11059200,by decide,by decide⟩ : ℚ) (⟨28350017,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9236_valid endpointValue9237_valid endpointPass9236_10
theorem atomReplay9236 : Numerics.SpanFeatureBounds (atomOwner ⟨9236,by decide⟩) (atomSpan ⟨9236,by decide⟩) (atomLeft ⟨9236,by decide⟩) (atomRight ⟨9236,by decide⟩) := by
  have hs : atomSpan ⟨9236,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9236,by decide⟩ = (⟨7474931,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9236,by decide⟩ = (⟨28350017,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9236_0_0j0
  · exact n9236_0_0j1
  · exact n9236_0_0j2
  · exact n9236_0_0j3
  · exact n9236_0_0j4
  · exact n9236_0_0j5
  · exact n9236_0_0j6
  · exact n9236_0_0j7
  · exact n9236_0_0j8
  · exact n9236_0_0j9
  · exact n9236_0_0j10
private theorem n9237_0_0j0 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t0
private theorem n9237_0_0j1 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t1
private theorem n9237_0_0j2 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t2
private theorem n9237_0_0j3 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t3
private theorem n9237_0_0j5 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t5
private theorem n9237_0_0j6 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9237_0_0v (fun _ => activeSpan135) n9237_0_0t6
private theorem n9237_0_0j7 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t7
private theorem n9237_0_0j8 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t8
private theorem n9237_0_0j9 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9237_0_0v (by simp) n9237_0_0t9
private theorem n9237_0_0j4 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9237_valid endpointValue9238_valid endpointPass9237_4
private theorem n9237_0_0j10 : SpanFeatureComponent (atomOwner ⟨9237,by decide⟩) 135 (⟨28350017,41943040,by decide,by decide⟩ : ℚ) (⟨95683511,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9237_valid endpointValue9238_valid endpointPass9237_10
theorem atomReplay9237 : Numerics.SpanFeatureBounds (atomOwner ⟨9237,by decide⟩) (atomSpan ⟨9237,by decide⟩) (atomLeft ⟨9237,by decide⟩) (atomRight ⟨9237,by decide⟩) := by
  have hs : atomSpan ⟨9237,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9237,by decide⟩ = (⟨28350017,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9237,by decide⟩ = (⟨95683511,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9237_0_0j0
  · exact n9237_0_0j1
  · exact n9237_0_0j2
  · exact n9237_0_0j3
  · exact n9237_0_0j4
  · exact n9237_0_0j5
  · exact n9237_0_0j6
  · exact n9237_0_0j7
  · exact n9237_0_0j8
  · exact n9237_0_0j9
  · exact n9237_0_0j10
private theorem n9238_0_0j0 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t0
private theorem n9238_0_0j1 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t1
private theorem n9238_0_0j2 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t2
private theorem n9238_0_0j3 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t3
private theorem n9238_0_0j5 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t5
private theorem n9238_0_0j6 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9238_0_0v (fun _ => activeSpan135) n9238_0_0t6
private theorem n9238_0_0j7 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t7
private theorem n9238_0_0j8 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t8
private theorem n9238_0_0j9 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9238_0_0v (by simp) n9238_0_0t9
private theorem n9238_0_0j4 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9238_valid endpointValue9239_valid endpointPass9238_4
private theorem n9238_0_0j10 : SpanFeatureComponent (atomOwner ⟨9238,by decide⟩) 135 (⟨95683511,141557760,by decide,by decide⟩ : ℚ) (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9238_valid endpointValue9239_valid endpointPass9238_10
theorem atomReplay9238 : Numerics.SpanFeatureBounds (atomOwner ⟨9238,by decide⟩) (atomSpan ⟨9238,by decide⟩) (atomLeft ⟨9238,by decide⟩) (atomRight ⟨9238,by decide⟩) := by
  have hs : atomSpan ⟨9238,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9238,by decide⟩ = (⟨95683511,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9238,by decide⟩ = (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9238_0_0j0
  · exact n9238_0_0j1
  · exact n9238_0_0j2
  · exact n9238_0_0j3
  · exact n9238_0_0j4
  · exact n9238_0_0j5
  · exact n9238_0_0j6
  · exact n9238_0_0j7
  · exact n9238_0_0j8
  · exact n9238_0_0j9
  · exact n9238_0_0j10
private theorem n9239_0_0j0 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t0
private theorem n9239_0_0j1 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t1
private theorem n9239_0_0j2 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t2
private theorem n9239_0_0j3 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t3
private theorem n9239_0_0j5 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t5
private theorem n9239_0_0j6 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9239_0_0v (fun _ => activeSpan135) n9239_0_0t6
private theorem n9239_0_0j7 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t7
private theorem n9239_0_0j8 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t8
private theorem n9239_0_0j9 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9239_0_0v (by simp) n9239_0_0t9
private theorem n9239_0_0j4 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9239_valid endpointValue9240_valid endpointPass9239_4
private theorem n9239_0_0j10 : SpanFeatureComponent (atomOwner ⟨9239,by decide⟩) 135 (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) (⟨2214999,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9239_valid endpointValue9240_valid endpointPass9239_10
theorem atomReplay9239 : Numerics.SpanFeatureBounds (atomOwner ⟨9239,by decide⟩) (atomSpan ⟨9239,by decide⟩) (atomLeft ⟨9239,by decide⟩) (atomRight ⟨9239,by decide⟩) := by
  have hs : atomSpan ⟨9239,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9239,by decide⟩ = (⟨3827429101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9239,by decide⟩ = (⟨2214999,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9239_0_0j0
  · exact n9239_0_0j1
  · exact n9239_0_0j2
  · exact n9239_0_0j3
  · exact n9239_0_0j4
  · exact n9239_0_0j5
  · exact n9239_0_0j6
  · exact n9239_0_0j7
  · exact n9239_0_0j8
  · exact n9239_0_0j9
  · exact n9239_0_0j10
private theorem n9240_0_0j0 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t0
private theorem n9240_0_0j1 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t1
private theorem n9240_0_0j2 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t2
private theorem n9240_0_0j3 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t3
private theorem n9240_0_0j5 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t5
private theorem n9240_0_0j6 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9240_0_0v (fun _ => activeSpan135) n9240_0_0t6
private theorem n9240_0_0j7 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t7
private theorem n9240_0_0j8 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t8
private theorem n9240_0_0j9 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9240_0_0v (by simp) n9240_0_0t9
private theorem n9240_0_0j4 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9240_valid endpointValue9241_valid endpointPass9240_4
private theorem n9240_0_0j10 : SpanFeatureComponent (atomOwner ⟨9240,by decide⟩) 135 (⟨2214999,3276800,by decide,by decide⟩ : ℚ) (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9240_valid endpointValue9241_valid endpointPass9240_10
theorem atomReplay9240 : Numerics.SpanFeatureBounds (atomOwner ⟨9240,by decide⟩) (atomSpan ⟨9240,by decide⟩) (atomLeft ⟨9240,by decide⟩) (atomRight ⟨9240,by decide⟩) := by
  have hs : atomSpan ⟨9240,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9240,by decide⟩ = (⟨2214999,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9240,by decide⟩ = (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9240_0_0j0
  · exact n9240_0_0j1
  · exact n9240_0_0j2
  · exact n9240_0_0j3
  · exact n9240_0_0j4
  · exact n9240_0_0j5
  · exact n9240_0_0j6
  · exact n9240_0_0j7
  · exact n9240_0_0j8
  · exact n9240_0_0j9
  · exact n9240_0_0j10
private theorem n9241_0_0j0 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t0
private theorem n9241_0_0j1 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t1
private theorem n9241_0_0j2 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t2
private theorem n9241_0_0j3 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t3
private theorem n9241_0_0j5 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t5
private theorem n9241_0_0j6 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9241_0_0v (fun _ => activeSpan135) n9241_0_0t6
private theorem n9241_0_0j7 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t7
private theorem n9241_0_0j8 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t8
private theorem n9241_0_0j9 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9241_0_0v (by simp) n9241_0_0t9
private theorem n9241_0_0j4 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9241_valid endpointValue9242_valid endpointPass9241_4
private theorem n9241_0_0j10 : SpanFeatureComponent (atomOwner ⟨9241,by decide⟩) 135 (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) (⟨95692453,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9241_valid endpointValue9242_valid endpointPass9241_10
theorem atomReplay9241 : Numerics.SpanFeatureBounds (atomOwner ⟨9241,by decide⟩) (atomSpan ⟨9241,by decide⟩) (atomLeft ⟨9241,by decide⟩) (atomRight ⟨9241,by decide⟩) := by
  have hs : atomSpan ⟨9241,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9241,by decide⟩ = (⟨3827607947,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9241,by decide⟩ = (⟨95692453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9241_0_0j0
  · exact n9241_0_0j1
  · exact n9241_0_0j2
  · exact n9241_0_0j3
  · exact n9241_0_0j4
  · exact n9241_0_0j5
  · exact n9241_0_0j6
  · exact n9241_0_0j7
  · exact n9241_0_0j8
  · exact n9241_0_0j9
  · exact n9241_0_0j10
private theorem n9242_0_0j0 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t0
private theorem n9242_0_0j1 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t1
private theorem n9242_0_0j2 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t2
private theorem n9242_0_0j3 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t3
private theorem n9242_0_0j5 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t5
private theorem n9242_0_0j6 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9242_0_0v (fun _ => activeSpan135) n9242_0_0t6
private theorem n9242_0_0j7 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t7
private theorem n9242_0_0j8 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t8
private theorem n9242_0_0j9 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9242_0_0v (by simp) n9242_0_0t9
private theorem n9242_0_0j4 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9242_valid endpointValue9243_valid endpointPass9242_4
private theorem n9242_0_0j10 : SpanFeatureComponent (atomOwner ⟨9242,by decide⟩) 135 (⟨95692453,141557760,by decide,by decide⟩ : ℚ) (⟨28353991,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9242_valid endpointValue9243_valid endpointPass9242_10
theorem atomReplay9242 : Numerics.SpanFeatureBounds (atomOwner ⟨9242,by decide⟩) (atomSpan ⟨9242,by decide⟩) (atomLeft ⟨9242,by decide⟩) (atomRight ⟨9242,by decide⟩) := by
  have hs : atomSpan ⟨9242,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9242,by decide⟩ = (⟨95692453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9242,by decide⟩ = (⟨28353991,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9242_0_0j0
  · exact n9242_0_0j1
  · exact n9242_0_0j2
  · exact n9242_0_0j3
  · exact n9242_0_0j4
  · exact n9242_0_0j5
  · exact n9242_0_0j6
  · exact n9242_0_0j7
  · exact n9242_0_0j8
  · exact n9242_0_0j9
  · exact n9242_0_0j10
private theorem n9243_0_0j0 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t0
private theorem n9243_0_0j1 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t1
private theorem n9243_0_0j2 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t2
private theorem n9243_0_0j3 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t3
private theorem n9243_0_0j5 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t5
private theorem n9243_0_0j6 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9243_0_0v (fun _ => activeSpan135) n9243_0_0t6
private theorem n9243_0_0j7 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t7
private theorem n9243_0_0j8 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t8
private theorem n9243_0_0j9 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9243_0_0v (by simp) n9243_0_0t9
private theorem n9243_0_0j4 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9243_valid endpointValue9244_valid endpointPass9243_4
private theorem n9243_0_0j10 : SpanFeatureComponent (atomOwner ⟨9243,by decide⟩) 135 (⟨28353991,41943040,by decide,by decide⟩ : ℚ) (⟨934541,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9243_valid endpointValue9244_valid endpointPass9243_10
theorem atomReplay9243 : Numerics.SpanFeatureBounds (atomOwner ⟨9243,by decide⟩) (atomSpan ⟨9243,by decide⟩) (atomLeft ⟨9243,by decide⟩) (atomRight ⟨9243,by decide⟩) := by
  have hs : atomSpan ⟨9243,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9243,by decide⟩ = (⟨28353991,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9243,by decide⟩ = (⟨934541,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9243_0_0j0
  · exact n9243_0_0j1
  · exact n9243_0_0j2
  · exact n9243_0_0j3
  · exact n9243_0_0j4
  · exact n9243_0_0j5
  · exact n9243_0_0j6
  · exact n9243_0_0j7
  · exact n9243_0_0j8
  · exact n9243_0_0j9
  · exact n9243_0_0j10
private theorem n9244_0_0j0 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t0
private theorem n9244_0_0j1 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t1
private theorem n9244_0_0j2 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t2
private theorem n9244_0_0j3 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t3
private theorem n9244_0_0j5 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t5
private theorem n9244_0_0j6 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9244_0_0v (fun _ => activeSpan135) n9244_0_0t6
private theorem n9244_0_0j7 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t7
private theorem n9244_0_0j8 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t8
private theorem n9244_0_0j9 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9244_0_0v (by simp) n9244_0_0t9
private theorem n9244_0_0j4 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9244_valid endpointValue9245_valid endpointPass9244_4
private theorem n9244_0_0j10 : SpanFeatureComponent (atomOwner ⟨9244,by decide⟩) 135 (⟨934541,1382400,by decide,by decide⟩ : ℚ) (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9244_valid endpointValue9245_valid endpointPass9244_10
theorem atomReplay9244 : Numerics.SpanFeatureBounds (atomOwner ⟨9244,by decide⟩) (atomSpan ⟨9244,by decide⟩) (atomLeft ⟨9244,by decide⟩) (atomRight ⟨9244,by decide⟩) := by
  have hs : atomSpan ⟨9244,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9244,by decide⟩ = (⟨934541,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9244,by decide⟩ = (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9244_0_0j0
  · exact n9244_0_0j1
  · exact n9244_0_0j2
  · exact n9244_0_0j3
  · exact n9244_0_0j4
  · exact n9244_0_0j5
  · exact n9244_0_0j6
  · exact n9244_0_0j7
  · exact n9244_0_0j8
  · exact n9244_0_0j9
  · exact n9244_0_0j10
private theorem n9245_0_0j0 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t0
private theorem n9245_0_0j1 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t1
private theorem n9245_0_0j2 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t2
private theorem n9245_0_0j3 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t3
private theorem n9245_0_0j5 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t5
private theorem n9245_0_0j6 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9245_0_0v (fun _ => activeSpan135) n9245_0_0t6
private theorem n9245_0_0j7 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t7
private theorem n9245_0_0j8 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t8
private theorem n9245_0_0j9 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9245_0_0v (by simp) n9245_0_0t9
private theorem n9245_0_0j4 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9245_valid endpointValue9246_valid endpointPass9245_4
private theorem n9245_0_0j10 : SpanFeatureComponent (atomOwner ⟨9245,by decide⟩) 135 (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) (⟨17722517,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9245_valid endpointValue9246_valid endpointPass9245_10
theorem atomReplay9245 : Numerics.SpanFeatureBounds (atomOwner ⟨9245,by decide⟩) (atomSpan ⟨9245,by decide⟩) (atomLeft ⟨9245,by decide⟩) (atomRight ⟨9245,by decide⟩) := by
  have hs : atomSpan ⟨9245,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9245,by decide⟩ = (⟨3827971567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9245,by decide⟩ = (⟨17722517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9245_0_0j0
  · exact n9245_0_0j1
  · exact n9245_0_0j2
  · exact n9245_0_0j3
  · exact n9245_0_0j4
  · exact n9245_0_0j5
  · exact n9245_0_0j6
  · exact n9245_0_0j7
  · exact n9245_0_0j8
  · exact n9245_0_0j9
  · exact n9245_0_0j10
private theorem n9246_0_0j0 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t0
private theorem n9246_0_0j1 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t1
private theorem n9246_0_0j2 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t2
private theorem n9246_0_0j3 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t3
private theorem n9246_0_0j5 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t5
private theorem n9246_0_0j6 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9246_0_0v (fun _ => activeSpan135) n9246_0_0t6
private theorem n9246_0_0j7 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t7
private theorem n9246_0_0j8 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t8
private theorem n9246_0_0j9 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9246_0_0v (by simp) n9246_0_0t9
private theorem n9246_0_0j4 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9246_valid endpointValue9247_valid endpointPass9246_4
private theorem n9246_0_0j10 : SpanFeatureComponent (atomOwner ⟨9246,by decide⟩) 135 (⟨17722517,26214400,by decide,by decide⟩ : ℚ) (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9246_valid endpointValue9247_valid endpointPass9246_10
theorem atomReplay9246 : Numerics.SpanFeatureBounds (atomOwner ⟨9246,by decide⟩) (atomSpan ⟨9246,by decide⟩) (atomLeft ⟨9246,by decide⟩) (atomRight ⟨9246,by decide⟩) := by
  have hs : atomSpan ⟨9246,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9246,by decide⟩ = (⟨17722517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9246,by decide⟩ = (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9246_0_0j0
  · exact n9246_0_0j1
  · exact n9246_0_0j2
  · exact n9246_0_0j3
  · exact n9246_0_0j4
  · exact n9246_0_0j5
  · exact n9246_0_0j6
  · exact n9246_0_0j7
  · exact n9246_0_0j8
  · exact n9246_0_0j9
  · exact n9246_0_0j10
private theorem n9247_0_0j0 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t0
private theorem n9247_0_0j1 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t1
private theorem n9247_0_0j2 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t2
private theorem n9247_0_0j3 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t3
private theorem n9247_0_0j5 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t5
private theorem n9247_0_0j6 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9247_0_0v (fun _ => activeSpan135) n9247_0_0t6
private theorem n9247_0_0j7 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t7
private theorem n9247_0_0j8 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t8
private theorem n9247_0_0j9 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9247_0_0v (by simp) n9247_0_0t9
private theorem n9247_0_0j4 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9247_valid endpointValue9248_valid endpointPass9247_4
private theorem n9247_0_0j10 : SpanFeatureComponent (atomOwner ⟨9247,by decide⟩) 135 (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) (⟨11963279,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9247_valid endpointValue9248_valid endpointPass9247_10
theorem atomReplay9247 : Numerics.SpanFeatureBounds (atomOwner ⟨9247,by decide⟩) (atomSpan ⟨9247,by decide⟩) (atomLeft ⟨9247,by decide⟩) (atomRight ⟨9247,by decide⟩) := by
  have hs : atomSpan ⟨9247,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9247,by decide⟩ = (⟨765631249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9247,by decide⟩ = (⟨11963279,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9247_0_0j0
  · exact n9247_0_0j1
  · exact n9247_0_0j2
  · exact n9247_0_0j3
  · exact n9247_0_0j4
  · exact n9247_0_0j5
  · exact n9247_0_0j6
  · exact n9247_0_0j7
  · exact n9247_0_0j8
  · exact n9247_0_0j9
  · exact n9247_0_0j10

theorem replayPart288 : CoversIndices AtomReplayed 9216 9248 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9216 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9216
  · intro h
    exact atomReplay9217
  · intro h
    exact atomReplay9218
  · intro h
    exact atomReplay9219
  · intro h
    exact atomReplay9220
  · intro h
    exact atomReplay9221
  · intro h
    exact atomReplay9222
  · intro h
    exact atomReplay9223
  · intro h
    exact atomReplay9224
  · intro h
    exact atomReplay9225
  · intro h
    exact atomReplay9226
  · intro h
    exact atomReplay9227
  · intro h
    exact atomReplay9228
  · intro h
    exact atomReplay9229
  · intro h
    exact atomReplay9230
  · intro h
    exact atomReplay9231
  · intro h
    exact atomReplay9232
  · intro h
    exact atomReplay9233
  · intro h
    exact atomReplay9234
  · intro h
    exact atomReplay9235
  · intro h
    exact atomReplay9236
  · intro h
    exact atomReplay9237
  · intro h
    exact atomReplay9238
  · intro h
    exact atomReplay9239
  · intro h
    exact atomReplay9240
  · intro h
    exact atomReplay9241
  · intro h
    exact atomReplay9242
  · intro h
    exact atomReplay9243
  · intro h
    exact atomReplay9244
  · intro h
    exact atomReplay9245
  · intro h
    exact atomReplay9246
  · intro h
    exact atomReplay9247
end Frankl.CertificateFeature
