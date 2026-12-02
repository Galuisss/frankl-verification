import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part191
import Frankl.CertificateFeatureReplay.Part189
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6112_0_0j0 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t0
private theorem n6112_0_0j1 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t1
private theorem n6112_0_0j2 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t2
private theorem n6112_0_0j3 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t3
private theorem n6112_0_0j5 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t5
private theorem n6112_0_0j6 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6112_0_0v (fun _ => activeSpan129) n6112_0_0t6
private theorem n6112_0_0j7 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t7
private theorem n6112_0_0j8 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t8
private theorem n6112_0_0j9 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6112_0_0v (by simp) n6112_0_0t9
private theorem n6112_0_0j4 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6112_valid endpointValue6113_valid endpointPass6112_4
private theorem n6112_0_0j10 : SpanFeatureComponent (atomOwner ⟨6112,by decide⟩) 129 (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) (⟨425903,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6112_valid endpointValue6113_valid endpointPass6112_10
theorem atomReplay6112 : Numerics.SpanFeatureBounds (atomOwner ⟨6112,by decide⟩) (atomSpan ⟨6112,by decide⟩) (atomLeft ⟨6112,by decide⟩) (atomRight ⟨6112,by decide⟩) := by
  have hs : atomSpan ⟨6112,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6112,by decide⟩ = (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6112,by decide⟩ = (⟨425903,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6112_0_0j0
  · exact n6112_0_0j1
  · exact n6112_0_0j2
  · exact n6112_0_0j3
  · exact n6112_0_0j4
  · exact n6112_0_0j5
  · exact n6112_0_0j6
  · exact n6112_0_0j7
  · exact n6112_0_0j8
  · exact n6112_0_0j9
  · exact n6112_0_0j10
private theorem n6113_0_0j0 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t0
private theorem n6113_0_0j1 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t1
private theorem n6113_0_0j2 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t2
private theorem n6113_0_0j3 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t3
private theorem n6113_0_0j5 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t5
private theorem n6113_0_0j6 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6113_0_0v (fun _ => activeSpan129) n6113_0_0t6
private theorem n6113_0_0j7 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t7
private theorem n6113_0_0j8 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t8
private theorem n6113_0_0j9 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6113_0_0v (by simp) n6113_0_0t9
private theorem n6113_0_0j4 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6113_valid endpointValue6114_valid endpointPass6113_4
private theorem n6113_0_0j10 : SpanFeatureComponent (atomOwner ⟨6113,by decide⟩) 129 (⟨425903,655360,by decide,by decide⟩ : ℚ) (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6113_valid endpointValue6114_valid endpointPass6113_10
theorem atomReplay6113 : Numerics.SpanFeatureBounds (atomOwner ⟨6113,by decide⟩) (atomSpan ⟨6113,by decide⟩) (atomLeft ⟨6113,by decide⟩) (atomRight ⟨6113,by decide⟩) := by
  have hs : atomSpan ⟨6113,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6113,by decide⟩ = (⟨425903,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6113,by decide⟩ = (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6113_0_0j0
  · exact n6113_0_0j1
  · exact n6113_0_0j2
  · exact n6113_0_0j3
  · exact n6113_0_0j4
  · exact n6113_0_0j5
  · exact n6113_0_0j6
  · exact n6113_0_0j7
  · exact n6113_0_0j8
  · exact n6113_0_0j9
  · exact n6113_0_0j10
private theorem n6114_0_0j0 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t0
private theorem n6114_0_0j1 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t1
private theorem n6114_0_0j2 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t2
private theorem n6114_0_0j3 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t3
private theorem n6114_0_0j5 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t5
private theorem n6114_0_0j6 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6114_0_0v (fun _ => activeSpan129) n6114_0_0t6
private theorem n6114_0_0j7 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t7
private theorem n6114_0_0j8 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t8
private theorem n6114_0_0j9 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6114_0_0v (by simp) n6114_0_0t9
private theorem n6114_0_0j4 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6114_valid endpointValue6115_valid endpointPass6114_4
private theorem n6114_0_0j10 : SpanFeatureComponent (atomOwner ⟨6114,by decide⟩) 129 (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) (⟨459984401,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6114_valid endpointValue6115_valid endpointPass6114_10
theorem atomReplay6114 : Numerics.SpanFeatureBounds (atomOwner ⟨6114,by decide⟩) (atomSpan ⟨6114,by decide⟩) (atomLeft ⟨6114,by decide⟩) (atomRight ⟨6114,by decide⟩) := by
  have hs : atomSpan ⟨6114,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6114,by decide⟩ = (⟨735967807,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6114,by decide⟩ = (⟨459984401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6114_0_0j0
  · exact n6114_0_0j1
  · exact n6114_0_0j2
  · exact n6114_0_0j3
  · exact n6114_0_0j4
  · exact n6114_0_0j5
  · exact n6114_0_0j6
  · exact n6114_0_0j7
  · exact n6114_0_0j8
  · exact n6114_0_0j9
  · exact n6114_0_0j10
private theorem n6115_0_0j0 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t0
private theorem n6115_0_0j1 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t1
private theorem n6115_0_0j2 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t2
private theorem n6115_0_0j3 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t3
private theorem n6115_0_0j5 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t5
private theorem n6115_0_0j6 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6115_0_0v (fun _ => activeSpan129) n6115_0_0t6
private theorem n6115_0_0j7 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t7
private theorem n6115_0_0j8 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t8
private theorem n6115_0_0j9 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6115_0_0v (by simp) n6115_0_0t9
private theorem n6115_0_0j4 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6115_valid endpointValue6116_valid endpointPass6115_4
private theorem n6115_0_0j10 : SpanFeatureComponent (atomOwner ⟨6115,by decide⟩) 129 (⟨459984401,707788800,by decide,by decide⟩ : ℚ) (⟨136292979,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6115_valid endpointValue6116_valid endpointPass6115_10
theorem atomReplay6115 : Numerics.SpanFeatureBounds (atomOwner ⟨6115,by decide⟩) (atomSpan ⟨6115,by decide⟩) (atomLeft ⟨6115,by decide⟩) (atomRight ⟨6115,by decide⟩) := by
  have hs : atomSpan ⟨6115,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6115,by decide⟩ = (⟨459984401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6115,by decide⟩ = (⟨136292979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6115_0_0j0
  · exact n6115_0_0j1
  · exact n6115_0_0j2
  · exact n6115_0_0j3
  · exact n6115_0_0j4
  · exact n6115_0_0j5
  · exact n6115_0_0j6
  · exact n6115_0_0j7
  · exact n6115_0_0j8
  · exact n6115_0_0j9
  · exact n6115_0_0j10
private theorem n6116_0_0j0 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t0
private theorem n6116_0_0j1 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t1
private theorem n6116_0_0j2 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t2
private theorem n6116_0_0j3 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t3
private theorem n6116_0_0j5 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t5
private theorem n6116_0_0j6 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6116_0_0v (fun _ => activeSpan129) n6116_0_0t6
private theorem n6116_0_0j7 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t7
private theorem n6116_0_0j8 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t8
private theorem n6116_0_0j9 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6116_0_0v (by simp) n6116_0_0t9
private theorem n6116_0_0j4 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6116_valid endpointValue6117_valid endpointPass6116_4
private theorem n6116_0_0j10 : SpanFeatureComponent (atomOwner ⟨6116,by decide⟩) 129 (⟨136292979,209715200,by decide,by decide⟩ : ℚ) (⟨112303,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6116_valid endpointValue6117_valid endpointPass6116_10
theorem atomReplay6116 : Numerics.SpanFeatureBounds (atomOwner ⟨6116,by decide⟩) (atomSpan ⟨6116,by decide⟩) (atomLeft ⟨6116,by decide⟩) (atomRight ⟨6116,by decide⟩) := by
  have hs : atomSpan ⟨6116,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6116,by decide⟩ = (⟨136292979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6116,by decide⟩ = (⟨112303,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6116_0_0j0
  · exact n6116_0_0j1
  · exact n6116_0_0j2
  · exact n6116_0_0j3
  · exact n6116_0_0j4
  · exact n6116_0_0j5
  · exact n6116_0_0j6
  · exact n6116_0_0j7
  · exact n6116_0_0j8
  · exact n6116_0_0j9
  · exact n6116_0_0j10
private theorem n6117_0_0j0 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t0
private theorem n6117_0_0j1 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t1
private theorem n6117_0_0j2 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t2
private theorem n6117_0_0j3 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t3
private theorem n6117_0_0j5 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t5
private theorem n6117_0_0j6 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6117_0_0v (fun _ => activeSpan129) n6117_0_0t6
private theorem n6117_0_0j7 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t7
private theorem n6117_0_0j8 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t8
private theorem n6117_0_0j9 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6117_0_0v (by simp) n6117_0_0t9
private theorem n6117_0_0j4 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6117_valid endpointValue6118_valid endpointPass6117_4
private theorem n6117_0_0j10 : SpanFeatureComponent (atomOwner ⟨6117,by decide⟩) 129 (⟨112303,172800,by decide,by decide⟩ : ℚ) (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6117_valid endpointValue6118_valid endpointPass6117_10
theorem atomReplay6117 : Numerics.SpanFeatureBounds (atomOwner ⟨6117,by decide⟩) (atomSpan ⟨6117,by decide⟩) (atomLeft ⟨6117,by decide⟩) (atomRight ⟨6117,by decide⟩) := by
  have hs : atomSpan ⟨6117,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6117,by decide⟩ = (⟨112303,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6117,by decide⟩ = (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6117_0_0j0
  · exact n6117_0_0j1
  · exact n6117_0_0j2
  · exact n6117_0_0j3
  · exact n6117_0_0j4
  · exact n6117_0_0j5
  · exact n6117_0_0j6
  · exact n6117_0_0j7
  · exact n6117_0_0j8
  · exact n6117_0_0j9
  · exact n6117_0_0j10
private theorem n6118_0_0j0 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t0
private theorem n6118_0_0j1 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t1
private theorem n6118_0_0j2 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t2
private theorem n6118_0_0j3 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t3
private theorem n6118_0_0j5 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t5
private theorem n6118_0_0j6 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6118_0_0v (fun _ => activeSpan129) n6118_0_0t6
private theorem n6118_0_0j7 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t7
private theorem n6118_0_0j8 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t8
private theorem n6118_0_0j9 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6118_0_0v (by simp) n6118_0_0t9
private theorem n6118_0_0j4 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6118_valid endpointValue6119_valid endpointPass6118_4
private theorem n6118_0_0j10 : SpanFeatureComponent (atomOwner ⟨6118,by decide⟩) 129 (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) (⟨3407417,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6118_valid endpointValue6119_valid endpointPass6118_10
theorem atomReplay6118 : Numerics.SpanFeatureBounds (atomOwner ⟨6118,by decide⟩) (atomSpan ⟨6118,by decide⟩) (atomLeft ⟨6118,by decide⟩) (atomRight ⟨6118,by decide⟩) := by
  have hs : atomSpan ⟨6118,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6118,by decide⟩ = (⟨735995603,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6118,by decide⟩ = (⟨3407417,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6118_0_0j0
  · exact n6118_0_0j1
  · exact n6118_0_0j2
  · exact n6118_0_0j3
  · exact n6118_0_0j4
  · exact n6118_0_0j5
  · exact n6118_0_0j6
  · exact n6118_0_0j7
  · exact n6118_0_0j8
  · exact n6118_0_0j9
  · exact n6118_0_0j10
private theorem n6119_0_0j0 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t0
private theorem n6119_0_0j1 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t1
private theorem n6119_0_0j2 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t2
private theorem n6119_0_0j3 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t3
private theorem n6119_0_0j5 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t5
private theorem n6119_0_0j6 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6119_0_0v (fun _ => activeSpan129) n6119_0_0t6
private theorem n6119_0_0j7 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t7
private theorem n6119_0_0j8 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t8
private theorem n6119_0_0j9 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6119_0_0v (by simp) n6119_0_0t9
private theorem n6119_0_0j4 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6119_valid endpointValue6120_valid endpointPass6119_4
private theorem n6119_0_0j10 : SpanFeatureComponent (atomOwner ⟨6119,by decide⟩) 129 (⟨3407417,5242880,by decide,by decide⟩ : ℚ) (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6119_valid endpointValue6120_valid endpointPass6119_10
theorem atomReplay6119 : Numerics.SpanFeatureBounds (atomOwner ⟨6119,by decide⟩) (atomSpan ⟨6119,by decide⟩) (atomLeft ⟨6119,by decide⟩) (atomRight ⟨6119,by decide⟩) := by
  have hs : atomSpan ⟨6119,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6119,by decide⟩ = (⟨3407417,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6119,by decide⟩ = (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6119_0_0j0
  · exact n6119_0_0j1
  · exact n6119_0_0j2
  · exact n6119_0_0j3
  · exact n6119_0_0j4
  · exact n6119_0_0j5
  · exact n6119_0_0j6
  · exact n6119_0_0j7
  · exact n6119_0_0j8
  · exact n6119_0_0j9
  · exact n6119_0_0j10
private theorem n6120_0_0j0 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t0
private theorem n6120_0_0j1 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t1
private theorem n6120_0_0j2 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t2
private theorem n6120_0_0j3 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t3
private theorem n6120_0_0j5 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t5
private theorem n6120_0_0j6 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6120_0_0v (fun _ => activeSpan129) n6120_0_0t6
private theorem n6120_0_0j7 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t7
private theorem n6120_0_0j8 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t8
private theorem n6120_0_0j9 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6120_0_0v (by simp) n6120_0_0t9
private theorem n6120_0_0j4 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6120_valid endpointValue6121_valid endpointPass6120_4
private theorem n6120_0_0j10 : SpanFeatureComponent (atomOwner ⟨6120,by decide⟩) 129 (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) (⟨57501127,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6120_valid endpointValue6121_valid endpointPass6120_10
theorem atomReplay6120 : Numerics.SpanFeatureBounds (atomOwner ⟨6120,by decide⟩) (atomSpan ⟨6120,by decide⟩) (atomLeft ⟨6120,by decide⟩) (atomRight ⟨6120,by decide⟩) := by
  have hs : atomSpan ⟨6120,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6120,by decide⟩ = (⟨3680041733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6120,by decide⟩ = (⟨57501127,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6120_0_0j0
  · exact n6120_0_0j1
  · exact n6120_0_0j2
  · exact n6120_0_0j3
  · exact n6120_0_0j4
  · exact n6120_0_0j5
  · exact n6120_0_0j6
  · exact n6120_0_0j7
  · exact n6120_0_0j8
  · exact n6120_0_0j9
  · exact n6120_0_0j10
private theorem n6121_0_0j0 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t0
private theorem n6121_0_0j1 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t1
private theorem n6121_0_0j2 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t2
private theorem n6121_0_0j3 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t3
private theorem n6121_0_0j5 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t5
private theorem n6121_0_0j6 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6121_0_0v (fun _ => activeSpan129) n6121_0_0t6
private theorem n6121_0_0j7 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t7
private theorem n6121_0_0j8 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t8
private theorem n6121_0_0j9 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6121_0_0v (by simp) n6121_0_0t9
private theorem n6121_0_0j4 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6121_valid endpointValue6122_valid endpointPass6121_4
private theorem n6121_0_0j10 : SpanFeatureComponent (atomOwner ⟨6121,by decide⟩) 129 (⟨57501127,88473600,by decide,by decide⟩ : ℚ) (⟨136300057,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6121_valid endpointValue6122_valid endpointPass6121_10
theorem atomReplay6121 : Numerics.SpanFeatureBounds (atomOwner ⟨6121,by decide⟩) (atomSpan ⟨6121,by decide⟩) (atomLeft ⟨6121,by decide⟩) (atomRight ⟨6121,by decide⟩) := by
  have hs : atomSpan ⟨6121,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6121,by decide⟩ = (⟨57501127,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6121,by decide⟩ = (⟨136300057,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6121_0_0j0
  · exact n6121_0_0j1
  · exact n6121_0_0j2
  · exact n6121_0_0j3
  · exact n6121_0_0j4
  · exact n6121_0_0j5
  · exact n6121_0_0j6
  · exact n6121_0_0j7
  · exact n6121_0_0j8
  · exact n6121_0_0j9
  · exact n6121_0_0j10
private theorem n6122_0_0j0 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t0
private theorem n6122_0_0j1 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t1
private theorem n6122_0_0j2 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t2
private theorem n6122_0_0j3 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t3
private theorem n6122_0_0j5 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t5
private theorem n6122_0_0j6 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6122_0_0v (fun _ => activeSpan129) n6122_0_0t6
private theorem n6122_0_0j7 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t7
private theorem n6122_0_0j8 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t8
private theorem n6122_0_0j9 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6122_0_0v (by simp) n6122_0_0t9
private theorem n6122_0_0j4 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6122_valid endpointValue6123_valid endpointPass6122_4
private theorem n6122_0_0j10 : SpanFeatureComponent (atomOwner ⟨6122,by decide⟩) 129 (⟨136300057,209715200,by decide,by decide⟩ : ℚ) (⟨92003249,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6122_valid endpointValue6123_valid endpointPass6122_10
theorem atomReplay6122 : Numerics.SpanFeatureBounds (atomOwner ⟨6122,by decide⟩) (atomSpan ⟨6122,by decide⟩) (atomLeft ⟨6122,by decide⟩) (atomRight ⟨6122,by decide⟩) := by
  have hs : atomSpan ⟨6122,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6122,by decide⟩ = (⟨136300057,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6122,by decide⟩ = (⟨92003249,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6122_0_0j0
  · exact n6122_0_0j1
  · exact n6122_0_0j2
  · exact n6122_0_0j3
  · exact n6122_0_0j4
  · exact n6122_0_0j5
  · exact n6122_0_0j6
  · exact n6122_0_0j7
  · exact n6122_0_0j8
  · exact n6122_0_0j9
  · exact n6122_0_0j10
private theorem n6123_0_0j0 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t0
private theorem n6123_0_0j1 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t1
private theorem n6123_0_0j2 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t2
private theorem n6123_0_0j3 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t3
private theorem n6123_0_0j5 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t5
private theorem n6123_0_0j6 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6123_0_0v (fun _ => activeSpan129) n6123_0_0t6
private theorem n6123_0_0j7 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t7
private theorem n6123_0_0j8 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t8
private theorem n6123_0_0j9 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6123_0_0v (by simp) n6123_0_0t9
private theorem n6123_0_0j4 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6123_valid endpointValue6124_valid endpointPass6123_4
private theorem n6123_0_0j10 : SpanFeatureComponent (atomOwner ⟨6123,by decide⟩) 129 (⟨92003249,141557760,by decide,by decide⟩ : ℚ) (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6123_valid endpointValue6124_valid endpointPass6123_10
theorem atomReplay6123 : Numerics.SpanFeatureBounds (atomOwner ⟨6123,by decide⟩) (atomSpan ⟨6123,by decide⟩) (atomLeft ⟨6123,by decide⟩) (atomRight ⟨6123,by decide⟩) := by
  have hs : atomSpan ⟨6123,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6123,by decide⟩ = (⟨92003249,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6123,by decide⟩ = (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6123_0_0j0
  · exact n6123_0_0j1
  · exact n6123_0_0j2
  · exact n6123_0_0j3
  · exact n6123_0_0j4
  · exact n6123_0_0j5
  · exact n6123_0_0j6
  · exact n6123_0_0j7
  · exact n6123_0_0j8
  · exact n6123_0_0j9
  · exact n6123_0_0j10
private theorem n6124_0_0j0 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t0
private theorem n6124_0_0j1 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t1
private theorem n6124_0_0j2 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t2
private theorem n6124_0_0j3 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t3
private theorem n6124_0_0j5 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t5
private theorem n6124_0_0j6 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6124_0_0v (fun _ => activeSpan129) n6124_0_0t6
private theorem n6124_0_0j7 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t7
private theorem n6124_0_0j8 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t8
private theorem n6124_0_0j9 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6124_0_0v (by simp) n6124_0_0t9
private theorem n6124_0_0j4 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6124_valid endpointValue6125_valid endpointPass6124_4
private theorem n6124_0_0j10 : SpanFeatureComponent (atomOwner ⟨6124,by decide⟩) 129 (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) (⟨266217,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6124_valid endpointValue6125_valid endpointPass6124_10
theorem atomReplay6124 : Numerics.SpanFeatureBounds (atomOwner ⟨6124,by decide⟩) (atomSpan ⟨6124,by decide⟩) (atomLeft ⟨6124,by decide⟩) (atomRight ⟨6124,by decide⟩) := by
  have hs : atomSpan ⟨6124,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6124,by decide⟩ = (⟨736031477,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6124,by decide⟩ = (⟨266217,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6124_0_0j0
  · exact n6124_0_0j1
  · exact n6124_0_0j2
  · exact n6124_0_0j3
  · exact n6124_0_0j4
  · exact n6124_0_0j5
  · exact n6124_0_0j6
  · exact n6124_0_0j7
  · exact n6124_0_0j8
  · exact n6124_0_0j9
  · exact n6124_0_0j10
private theorem n6125_0_0j0 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t0
private theorem n6125_0_0j1 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t1
private theorem n6125_0_0j2 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t2
private theorem n6125_0_0j3 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t3
private theorem n6125_0_0j5 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t5
private theorem n6125_0_0j6 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6125_0_0v (fun _ => activeSpan129) n6125_0_0t6
private theorem n6125_0_0j7 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t7
private theorem n6125_0_0j8 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t8
private theorem n6125_0_0j9 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6125_0_0v (by simp) n6125_0_0t9
private theorem n6125_0_0j4 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6125_valid endpointValue6126_valid endpointPass6125_4
private theorem n6125_0_0j10 : SpanFeatureComponent (atomOwner ⟨6125,by decide⟩) 129 (⟨266217,409600,by decide,by decide⟩ : ℚ) (⟨460029203,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6125_valid endpointValue6126_valid endpointPass6125_10
theorem atomReplay6125 : Numerics.SpanFeatureBounds (atomOwner ⟨6125,by decide⟩) (atomSpan ⟨6125,by decide⟩) (atomLeft ⟨6125,by decide⟩) (atomRight ⟨6125,by decide⟩) := by
  have hs : atomSpan ⟨6125,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6125,by decide⟩ = (⟨266217,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6125,by decide⟩ = (⟨460029203,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6125_0_0j0
  · exact n6125_0_0j1
  · exact n6125_0_0j2
  · exact n6125_0_0j3
  · exact n6125_0_0j4
  · exact n6125_0_0j5
  · exact n6125_0_0j6
  · exact n6125_0_0j7
  · exact n6125_0_0j8
  · exact n6125_0_0j9
  · exact n6125_0_0j10
private theorem n6126_0_0j0 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t0
private theorem n6126_0_0j1 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t1
private theorem n6126_0_0j2 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t2
private theorem n6126_0_0j3 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t3
private theorem n6126_0_0j5 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t5
private theorem n6126_0_0j6 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6126_0_0v (fun _ => activeSpan129) n6126_0_0t6
private theorem n6126_0_0j7 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t7
private theorem n6126_0_0j8 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t8
private theorem n6126_0_0j9 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6126_0_0v (by simp) n6126_0_0t9
private theorem n6126_0_0j4 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6126_valid endpointValue6127_valid endpointPass6126_4
private theorem n6126_0_0j10 : SpanFeatureComponent (atomOwner ⟨6126,by decide⟩) 129 (⟨460029203,707788800,by decide,by decide⟩ : ℚ) (⟨11500873,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6126_valid endpointValue6127_valid endpointPass6126_10
theorem atomReplay6126 : Numerics.SpanFeatureBounds (atomOwner ⟨6126,by decide⟩) (atomSpan ⟨6126,by decide⟩) (atomLeft ⟨6126,by decide⟩) (atomRight ⟨6126,by decide⟩) := by
  have hs : atomSpan ⟨6126,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6126,by decide⟩ = (⟨460029203,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6126,by decide⟩ = (⟨11500873,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6126_0_0j0
  · exact n6126_0_0j1
  · exact n6126_0_0j2
  · exact n6126_0_0j3
  · exact n6126_0_0j4
  · exact n6126_0_0j5
  · exact n6126_0_0j6
  · exact n6126_0_0j7
  · exact n6126_0_0j8
  · exact n6126_0_0j9
  · exact n6126_0_0j10
private theorem n6127_0_0j0 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t0
private theorem n6127_0_0j1 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t1
private theorem n6127_0_0j2 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t2
private theorem n6127_0_0j3 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t3
private theorem n6127_0_0j5 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t5
private theorem n6127_0_0j6 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6127_0_0v (fun _ => activeSpan129) n6127_0_0t6
private theorem n6127_0_0j7 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t7
private theorem n6127_0_0j8 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t8
private theorem n6127_0_0j9 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6127_0_0v (by simp) n6127_0_0t9
private theorem n6127_0_0j4 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6127_valid endpointValue6128_valid endpointPass6127_4
private theorem n6127_0_0j10 : SpanFeatureComponent (atomOwner ⟨6127,by decide⟩) 129 (⟨11500873,17694720,by decide,by decide⟩ : ℚ) (⟨17038523,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6127_valid endpointValue6128_valid endpointPass6127_10
theorem atomReplay6127 : Numerics.SpanFeatureBounds (atomOwner ⟨6127,by decide⟩) (atomSpan ⟨6127,by decide⟩) (atomLeft ⟨6127,by decide⟩) (atomRight ⟨6127,by decide⟩) := by
  have hs : atomSpan ⟨6127,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6127,by decide⟩ = (⟨11500873,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6127,by decide⟩ = (⟨17038523,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6127_0_0j0
  · exact n6127_0_0j1
  · exact n6127_0_0j2
  · exact n6127_0_0j3
  · exact n6127_0_0j4
  · exact n6127_0_0j5
  · exact n6127_0_0j6
  · exact n6127_0_0j7
  · exact n6127_0_0j8
  · exact n6127_0_0j9
  · exact n6127_0_0j10
private theorem n6128_0_0j0 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t0
private theorem n6128_0_0j1 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t1
private theorem n6128_0_0j2 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t2
private theorem n6128_0_0j3 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t3
private theorem n6128_0_0j5 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t5
private theorem n6128_0_0j6 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6128_0_0v (fun _ => activeSpan129) n6128_0_0t6
private theorem n6128_0_0j7 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t7
private theorem n6128_0_0j8 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t8
private theorem n6128_0_0j9 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6128_0_0v (by simp) n6128_0_0t9
private theorem n6128_0_0j4 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6128_valid endpointValue6129_valid endpointPass6128_4
private theorem n6128_0_0j10 : SpanFeatureComponent (atomOwner ⟨6128,by decide⟩) 129 (⟨17038523,26214400,by decide,by decide⟩ : ℚ) (⟨35941,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6128_valid endpointValue6129_valid endpointPass6128_10
theorem atomReplay6128 : Numerics.SpanFeatureBounds (atomOwner ⟨6128,by decide⟩) (atomSpan ⟨6128,by decide⟩) (atomLeft ⟨6128,by decide⟩) (atomRight ⟨6128,by decide⟩) := by
  have hs : atomSpan ⟨6128,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6128,by decide⟩ = (⟨17038523,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6128,by decide⟩ = (⟨35941,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6128_0_0j0
  · exact n6128_0_0j1
  · exact n6128_0_0j2
  · exact n6128_0_0j3
  · exact n6128_0_0j4
  · exact n6128_0_0j5
  · exact n6128_0_0j6
  · exact n6128_0_0j7
  · exact n6128_0_0j8
  · exact n6128_0_0j9
  · exact n6128_0_0j10
private theorem n6129_0_0j0 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t0
private theorem n6129_0_0j1 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t1
private theorem n6129_0_0j2 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t2
private theorem n6129_0_0j3 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t3
private theorem n6129_0_0j5 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t5
private theorem n6129_0_0j6 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6129_0_0v (fun _ => activeSpan129) n6129_0_0t6
private theorem n6129_0_0j7 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t7
private theorem n6129_0_0j8 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t8
private theorem n6129_0_0j9 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6129_0_0v (by simp) n6129_0_0t9
private theorem n6129_0_0j4 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6129_valid endpointValue6130_valid endpointPass6129_4
private theorem n6129_0_0j10 : SpanFeatureComponent (atomOwner ⟨6129,by decide⟩) 129 (⟨35941,55296,by decide,by decide⟩ : ℚ) (⟨460048951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6129_valid endpointValue6130_valid endpointPass6129_10
theorem atomReplay6129 : Numerics.SpanFeatureBounds (atomOwner ⟨6129,by decide⟩) (atomSpan ⟨6129,by decide⟩) (atomLeft ⟨6129,by decide⟩) (atomRight ⟨6129,by decide⟩) := by
  have hs : atomSpan ⟨6129,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6129,by decide⟩ = (⟨35941,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6129,by decide⟩ = (⟨460048951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6129_0_0j0
  · exact n6129_0_0j1
  · exact n6129_0_0j2
  · exact n6129_0_0j3
  · exact n6129_0_0j4
  · exact n6129_0_0j5
  · exact n6129_0_0j6
  · exact n6129_0_0j7
  · exact n6129_0_0j8
  · exact n6129_0_0j9
  · exact n6129_0_0j10
private theorem n6130_0_0j0 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t0
private theorem n6130_0_0j1 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t1
private theorem n6130_0_0j2 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t2
private theorem n6130_0_0j3 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t3
private theorem n6130_0_0j5 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t5
private theorem n6130_0_0j6 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6130_0_0v (fun _ => activeSpan129) n6130_0_0t6
private theorem n6130_0_0j7 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t7
private theorem n6130_0_0j8 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t8
private theorem n6130_0_0j9 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6130_0_0v (by simp) n6130_0_0t9
private theorem n6130_0_0j4 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6130_valid endpointValue6131_valid endpointPass6130_4
private theorem n6130_0_0j10 : SpanFeatureComponent (atomOwner ⟨6130,by decide⟩) 129 (⟨460048951,707788800,by decide,by decide⟩ : ℚ) (⟨2129873,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6130_valid endpointValue6131_valid endpointPass6130_10
theorem atomReplay6130 : Numerics.SpanFeatureBounds (atomOwner ⟨6130,by decide⟩) (atomSpan ⟨6130,by decide⟩) (atomLeft ⟨6130,by decide⟩) (atomRight ⟨6130,by decide⟩) := by
  have hs : atomSpan ⟨6130,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6130,by decide⟩ = (⟨460048951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6130,by decide⟩ = (⟨2129873,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6130_0_0j0
  · exact n6130_0_0j1
  · exact n6130_0_0j2
  · exact n6130_0_0j3
  · exact n6130_0_0j4
  · exact n6130_0_0j5
  · exact n6130_0_0j6
  · exact n6130_0_0j7
  · exact n6130_0_0j8
  · exact n6130_0_0j9
  · exact n6130_0_0j10
private theorem n6131_0_0j0 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t0
private theorem n6131_0_0j1 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t1
private theorem n6131_0_0j2 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t2
private theorem n6131_0_0j3 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t3
private theorem n6131_0_0j5 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t5
private theorem n6131_0_0j6 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6131_0_0v (fun _ => activeSpan129) n6131_0_0t6
private theorem n6131_0_0j7 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t7
private theorem n6131_0_0j8 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t8
private theorem n6131_0_0j9 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6131_0_0v (by simp) n6131_0_0t9
private theorem n6131_0_0j4 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6131_valid endpointValue6132_valid endpointPass6131_4
private theorem n6131_0_0j10 : SpanFeatureComponent (atomOwner ⟨6131,by decide⟩) 129 (⟨2129873,3276800,by decide,by decide⟩ : ℚ) (⟨7188409,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6131_valid endpointValue6132_valid endpointPass6131_10
theorem atomReplay6131 : Numerics.SpanFeatureBounds (atomOwner ⟨6131,by decide⟩) (atomSpan ⟨6131,by decide⟩) (atomLeft ⟨6131,by decide⟩) (atomRight ⟨6131,by decide⟩) := by
  have hs : atomSpan ⟨6131,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6131,by decide⟩ = (⟨2129873,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6131,by decide⟩ = (⟨7188409,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6131_0_0j0
  · exact n6131_0_0j1
  · exact n6131_0_0j2
  · exact n6131_0_0j3
  · exact n6131_0_0j4
  · exact n6131_0_0j5
  · exact n6131_0_0j6
  · exact n6131_0_0j7
  · exact n6131_0_0j8
  · exact n6131_0_0j9
  · exact n6131_0_0j10
private theorem n6132_0_0j0 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t0
private theorem n6132_0_0j1 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t1
private theorem n6132_0_0j2 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t2
private theorem n6132_0_0j3 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t3
private theorem n6132_0_0j5 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t5
private theorem n6132_0_0j6 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6132_0_0v (fun _ => activeSpan129) n6132_0_0t6
private theorem n6132_0_0j7 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t7
private theorem n6132_0_0j8 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t8
private theorem n6132_0_0j9 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6132_0_0v (by simp) n6132_0_0t9
private theorem n6132_0_0j4 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6132_valid endpointValue6133_valid endpointPass6132_4
private theorem n6132_0_0j10 : SpanFeatureComponent (atomOwner ⟨6132,by decide⟩) 129 (⟨7188409,11059200,by decide,by decide⟩ : ℚ) (⟨13,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6132_valid endpointValue6133_valid endpointPass6132_10
theorem atomReplay6132 : Numerics.SpanFeatureBounds (atomOwner ⟨6132,by decide⟩) (atomSpan ⟨6132,by decide⟩) (atomLeft ⟨6132,by decide⟩) (atomRight ⟨6132,by decide⟩) := by
  have hs : atomSpan ⟨6132,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6132,by decide⟩ = (⟨7188409,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6132,by decide⟩ = (⟨13,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6132_0_0j0
  · exact n6132_0_0j1
  · exact n6132_0_0j2
  · exact n6132_0_0j3
  · exact n6132_0_0j4
  · exact n6132_0_0j5
  · exact n6132_0_0j6
  · exact n6132_0_0j7
  · exact n6132_0_0j8
  · exact n6132_0_0j9
  · exact n6132_0_0j10
private theorem n6133_0_0j0 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t0
private theorem n6133_0_0j1 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t1
private theorem n6133_0_0j2 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t2
private theorem n6133_0_0j3 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t3
private theorem n6133_0_0j5 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t5
private theorem n6133_0_0j6 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6133_0_0v (fun _ => activeSpan130) n6133_0_0t6
private theorem n6133_0_0j7 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t7
private theorem n6133_0_0j8 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t8
private theorem n6133_0_0j9 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6133_0_0v (by simp) n6133_0_0t9
private theorem n6133_0_0j4 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6133_valid endpointValue6134_valid endpointPass6133_4
private theorem n6133_0_0j10 : SpanFeatureComponent (atomOwner ⟨6133,by decide⟩) 130 (⟨13,20,by decide,by decide⟩ : ℚ) (⟨7188551,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6133_valid endpointValue6134_valid endpointPass6133_10
theorem atomReplay6133 : Numerics.SpanFeatureBounds (atomOwner ⟨6133,by decide⟩) (atomSpan ⟨6133,by decide⟩) (atomLeft ⟨6133,by decide⟩) (atomRight ⟨6133,by decide⟩) := by
  have hs : atomSpan ⟨6133,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6133,by decide⟩ = (⟨13,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6133,by decide⟩ = (⟨7188551,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6133_0_0j0
  · exact n6133_0_0j1
  · exact n6133_0_0j2
  · exact n6133_0_0j3
  · exact n6133_0_0j4
  · exact n6133_0_0j5
  · exact n6133_0_0j6
  · exact n6133_0_0j7
  · exact n6133_0_0j8
  · exact n6133_0_0j9
  · exact n6133_0_0j10
private theorem n6134_0_0j0 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t0
private theorem n6134_0_0j1 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t1
private theorem n6134_0_0j2 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t2
private theorem n6134_0_0j3 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t3
private theorem n6134_0_0j5 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t5
private theorem n6134_0_0j6 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6134_0_0v (fun _ => activeSpan130) n6134_0_0t6
private theorem n6134_0_0j7 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t7
private theorem n6134_0_0j8 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t8
private theorem n6134_0_0j9 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6134_0_0v (by simp) n6134_0_0t9
private theorem n6134_0_0j4 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6134_valid endpointValue6135_valid endpointPass6134_4
private theorem n6134_0_0j10 : SpanFeatureComponent (atomOwner ⟨6134,by decide⟩) 130 (⟨7188551,11059200,by decide,by decide⟩ : ℚ) (⟨2129967,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6134_valid endpointValue6135_valid endpointPass6134_10
theorem atomReplay6134 : Numerics.SpanFeatureBounds (atomOwner ⟨6134,by decide⟩) (atomSpan ⟨6134,by decide⟩) (atomLeft ⟨6134,by decide⟩) (atomRight ⟨6134,by decide⟩) := by
  have hs : atomSpan ⟨6134,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6134,by decide⟩ = (⟨7188551,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6134,by decide⟩ = (⟨2129967,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6134_0_0j0
  · exact n6134_0_0j1
  · exact n6134_0_0j2
  · exact n6134_0_0j3
  · exact n6134_0_0j4
  · exact n6134_0_0j5
  · exact n6134_0_0j6
  · exact n6134_0_0j7
  · exact n6134_0_0j8
  · exact n6134_0_0j9
  · exact n6134_0_0j10
private theorem n6135_0_0j0 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t0
private theorem n6135_0_0j1 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t1
private theorem n6135_0_0j2 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t2
private theorem n6135_0_0j3 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t3
private theorem n6135_0_0j5 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t5
private theorem n6135_0_0j6 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6135_0_0v (fun _ => activeSpan130) n6135_0_0t6
private theorem n6135_0_0j7 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t7
private theorem n6135_0_0j8 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t8
private theorem n6135_0_0j9 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6135_0_0v (by simp) n6135_0_0t9
private theorem n6135_0_0j4 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6135_valid endpointValue6136_valid endpointPass6135_4
private theorem n6135_0_0j10 : SpanFeatureComponent (atomOwner ⟨6135,by decide⟩) 130 (⟨2129967,3276800,by decide,by decide⟩ : ℚ) (⟨460076489,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6135_valid endpointValue6136_valid endpointPass6135_10
theorem atomReplay6135 : Numerics.SpanFeatureBounds (atomOwner ⟨6135,by decide⟩) (atomSpan ⟨6135,by decide⟩) (atomLeft ⟨6135,by decide⟩) (atomRight ⟨6135,by decide⟩) := by
  have hs : atomSpan ⟨6135,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6135,by decide⟩ = (⟨2129967,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6135,by decide⟩ = (⟨460076489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6135_0_0j0
  · exact n6135_0_0j1
  · exact n6135_0_0j2
  · exact n6135_0_0j3
  · exact n6135_0_0j4
  · exact n6135_0_0j5
  · exact n6135_0_0j6
  · exact n6135_0_0j7
  · exact n6135_0_0j8
  · exact n6135_0_0j9
  · exact n6135_0_0j10
private theorem n6136_0_0j0 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t0
private theorem n6136_0_0j1 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t1
private theorem n6136_0_0j2 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t2
private theorem n6136_0_0j3 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t3
private theorem n6136_0_0j5 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t5
private theorem n6136_0_0j6 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6136_0_0v (fun _ => activeSpan130) n6136_0_0t6
private theorem n6136_0_0j7 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t7
private theorem n6136_0_0j8 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t8
private theorem n6136_0_0j9 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6136_0_0v (by simp) n6136_0_0t9
private theorem n6136_0_0j4 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6136_valid endpointValue6137_valid endpointPass6136_4
private theorem n6136_0_0j10 : SpanFeatureComponent (atomOwner ⟨6136,by decide⟩) 130 (⟨460076489,707788800,by decide,by decide⟩ : ℚ) (⟨179719,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6136_valid endpointValue6137_valid endpointPass6136_10
theorem atomReplay6136 : Numerics.SpanFeatureBounds (atomOwner ⟨6136,by decide⟩) (atomSpan ⟨6136,by decide⟩) (atomLeft ⟨6136,by decide⟩) (atomRight ⟨6136,by decide⟩) := by
  have hs : atomSpan ⟨6136,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6136,by decide⟩ = (⟨460076489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6136,by decide⟩ = (⟨179719,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6136_0_0j0
  · exact n6136_0_0j1
  · exact n6136_0_0j2
  · exact n6136_0_0j3
  · exact n6136_0_0j4
  · exact n6136_0_0j5
  · exact n6136_0_0j6
  · exact n6136_0_0j7
  · exact n6136_0_0j8
  · exact n6136_0_0j9
  · exact n6136_0_0j10
private theorem n6137_0_0j0 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t0
private theorem n6137_0_0j1 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t1
private theorem n6137_0_0j2 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t2
private theorem n6137_0_0j3 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t3
private theorem n6137_0_0j5 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t5
private theorem n6137_0_0j6 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6137_0_0v (fun _ => activeSpan130) n6137_0_0t6
private theorem n6137_0_0j7 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t7
private theorem n6137_0_0j8 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t8
private theorem n6137_0_0j9 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6137_0_0v (by simp) n6137_0_0t9
private theorem n6137_0_0j4 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6137_valid endpointValue6138_valid endpointPass6137_4
private theorem n6137_0_0j10 : SpanFeatureComponent (atomOwner ⟨6137,by decide⟩) 130 (⟨179719,276480,by decide,by decide⟩ : ℚ) (⟨17040197,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6137_valid endpointValue6138_valid endpointPass6137_10
theorem atomReplay6137 : Numerics.SpanFeatureBounds (atomOwner ⟨6137,by decide⟩) (atomSpan ⟨6137,by decide⟩) (atomLeft ⟨6137,by decide⟩) (atomRight ⟨6137,by decide⟩) := by
  have hs : atomSpan ⟨6137,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6137,by decide⟩ = (⟨179719,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6137,by decide⟩ = (⟨17040197,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6137_0_0j0
  · exact n6137_0_0j1
  · exact n6137_0_0j2
  · exact n6137_0_0j3
  · exact n6137_0_0j4
  · exact n6137_0_0j5
  · exact n6137_0_0j6
  · exact n6137_0_0j7
  · exact n6137_0_0j8
  · exact n6137_0_0j9
  · exact n6137_0_0j10
private theorem n6138_0_0j0 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t0
private theorem n6138_0_0j1 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t1
private theorem n6138_0_0j2 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t2
private theorem n6138_0_0j3 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t3
private theorem n6138_0_0j5 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t5
private theorem n6138_0_0j6 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6138_0_0v (fun _ => activeSpan130) n6138_0_0t6
private theorem n6138_0_0j7 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t7
private theorem n6138_0_0j8 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t8
private theorem n6138_0_0j9 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6138_0_0v (by simp) n6138_0_0t9
private theorem n6138_0_0j4 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6138_valid endpointValue6139_valid endpointPass6138_4
private theorem n6138_0_0j10 : SpanFeatureComponent (atomOwner ⟨6138,by decide⟩) 130 (⟨17040197,26214400,by decide,by decide⟩ : ℚ) (⟨11502263,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6138_valid endpointValue6139_valid endpointPass6138_10
theorem atomReplay6138 : Numerics.SpanFeatureBounds (atomOwner ⟨6138,by decide⟩) (atomSpan ⟨6138,by decide⟩) (atomLeft ⟨6138,by decide⟩) (atomRight ⟨6138,by decide⟩) := by
  have hs : atomSpan ⟨6138,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6138,by decide⟩ = (⟨17040197,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6138,by decide⟩ = (⟨11502263,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6138_0_0j0
  · exact n6138_0_0j1
  · exact n6138_0_0j2
  · exact n6138_0_0j3
  · exact n6138_0_0j4
  · exact n6138_0_0j5
  · exact n6138_0_0j6
  · exact n6138_0_0j7
  · exact n6138_0_0j8
  · exact n6138_0_0j9
  · exact n6138_0_0j10
private theorem n6139_0_0j0 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t0
private theorem n6139_0_0j1 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t1
private theorem n6139_0_0j2 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t2
private theorem n6139_0_0j3 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t3
private theorem n6139_0_0j5 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t5
private theorem n6139_0_0j6 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6139_0_0v (fun _ => activeSpan130) n6139_0_0t6
private theorem n6139_0_0j7 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t7
private theorem n6139_0_0j8 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t8
private theorem n6139_0_0j9 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6139_0_0v (by simp) n6139_0_0t9
private theorem n6139_0_0j4 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6139_valid endpointValue6140_valid endpointPass6139_4
private theorem n6139_0_0j10 : SpanFeatureComponent (atomOwner ⟨6139,by decide⟩) 130 (⟨11502263,17694720,by decide,by decide⟩ : ℚ) (⟨460096237,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6139_valid endpointValue6140_valid endpointPass6139_10
theorem atomReplay6139 : Numerics.SpanFeatureBounds (atomOwner ⟨6139,by decide⟩) (atomSpan ⟨6139,by decide⟩) (atomLeft ⟨6139,by decide⟩) (atomRight ⟨6139,by decide⟩) := by
  have hs : atomSpan ⟨6139,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6139,by decide⟩ = (⟨11502263,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6139,by decide⟩ = (⟨460096237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6139_0_0j0
  · exact n6139_0_0j1
  · exact n6139_0_0j2
  · exact n6139_0_0j3
  · exact n6139_0_0j4
  · exact n6139_0_0j5
  · exact n6139_0_0j6
  · exact n6139_0_0j7
  · exact n6139_0_0j8
  · exact n6139_0_0j9
  · exact n6139_0_0j10
private theorem n6140_0_0j0 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t0
private theorem n6140_0_0j1 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t1
private theorem n6140_0_0j2 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t2
private theorem n6140_0_0j3 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t3
private theorem n6140_0_0j5 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t5
private theorem n6140_0_0j6 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6140_0_0v (fun _ => activeSpan130) n6140_0_0t6
private theorem n6140_0_0j7 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t7
private theorem n6140_0_0j8 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t8
private theorem n6140_0_0j9 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6140_0_0v (by simp) n6140_0_0t9
private theorem n6140_0_0j4 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6140_valid endpointValue6141_valid endpointPass6140_4
private theorem n6140_0_0j10 : SpanFeatureComponent (atomOwner ⟨6140,by decide⟩) 130 (⟨460096237,707788800,by decide,by decide⟩ : ℚ) (⟨266263,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6140_valid endpointValue6141_valid endpointPass6140_10
theorem atomReplay6140 : Numerics.SpanFeatureBounds (atomOwner ⟨6140,by decide⟩) (atomSpan ⟨6140,by decide⟩) (atomLeft ⟨6140,by decide⟩) (atomRight ⟨6140,by decide⟩) := by
  have hs : atomSpan ⟨6140,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6140,by decide⟩ = (⟨460096237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6140,by decide⟩ = (⟨266263,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6140_0_0j0
  · exact n6140_0_0j1
  · exact n6140_0_0j2
  · exact n6140_0_0j3
  · exact n6140_0_0j4
  · exact n6140_0_0j5
  · exact n6140_0_0j6
  · exact n6140_0_0j7
  · exact n6140_0_0j8
  · exact n6140_0_0j9
  · exact n6140_0_0j10
private theorem n6141_0_0j0 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t0
private theorem n6141_0_0j1 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t1
private theorem n6141_0_0j2 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t2
private theorem n6141_0_0j3 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t3
private theorem n6141_0_0j5 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t5
private theorem n6141_0_0j6 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6141_0_0v (fun _ => activeSpan130) n6141_0_0t6
private theorem n6141_0_0j7 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t7
private theorem n6141_0_0j8 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t8
private theorem n6141_0_0j9 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6141_0_0v (by simp) n6141_0_0t9
private theorem n6141_0_0j4 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6141_valid endpointValue6142_valid endpointPass6141_4
private theorem n6141_0_0j10 : SpanFeatureComponent (atomOwner ⟨6141,by decide⟩) 130 (⟨266263,409600,by decide,by decide⟩ : ℚ) (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6141_valid endpointValue6142_valid endpointPass6141_10
theorem atomReplay6141 : Numerics.SpanFeatureBounds (atomOwner ⟨6141,by decide⟩) (atomSpan ⟨6141,by decide⟩) (atomLeft ⟨6141,by decide⟩) (atomRight ⟨6141,by decide⟩) := by
  have hs : atomSpan ⟨6141,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6141,by decide⟩ = (⟨266263,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6141,by decide⟩ = (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6141_0_0j0
  · exact n6141_0_0j1
  · exact n6141_0_0j2
  · exact n6141_0_0j3
  · exact n6141_0_0j4
  · exact n6141_0_0j5
  · exact n6141_0_0j6
  · exact n6141_0_0j7
  · exact n6141_0_0j8
  · exact n6141_0_0j9
  · exact n6141_0_0j10
private theorem n6142_0_0j0 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t0
private theorem n6142_0_0j1 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t1
private theorem n6142_0_0j2 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t2
private theorem n6142_0_0j3 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t3
private theorem n6142_0_0j5 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t5
private theorem n6142_0_0j6 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6142_0_0v (fun _ => activeSpan130) n6142_0_0t6
private theorem n6142_0_0j7 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t7
private theorem n6142_0_0j8 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t8
private theorem n6142_0_0j9 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6142_0_0v (by simp) n6142_0_0t9
private theorem n6142_0_0j4 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6142_valid endpointValue6143_valid endpointPass6142_4
private theorem n6142_0_0j10 : SpanFeatureComponent (atomOwner ⟨6142,by decide⟩) 130 (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) (⟨92021839,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6142_valid endpointValue6143_valid endpointPass6142_10
theorem atomReplay6142 : Numerics.SpanFeatureBounds (atomOwner ⟨6142,by decide⟩) (atomSpan ⟨6142,by decide⟩) (atomLeft ⟨6142,by decide⟩) (atomRight ⟨6142,by decide⟩) := by
  have hs : atomSpan ⟨6142,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6142,by decide⟩ = (⟨736169227,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6142,by decide⟩ = (⟨92021839,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6142_0_0j0
  · exact n6142_0_0j1
  · exact n6142_0_0j2
  · exact n6142_0_0j3
  · exact n6142_0_0j4
  · exact n6142_0_0j5
  · exact n6142_0_0j6
  · exact n6142_0_0j7
  · exact n6142_0_0j8
  · exact n6142_0_0j9
  · exact n6142_0_0j10
private theorem n6143_0_0j0 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t0
private theorem n6143_0_0j1 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t1
private theorem n6143_0_0j2 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t2
private theorem n6143_0_0j3 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t3
private theorem n6143_0_0j5 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t5
private theorem n6143_0_0j6 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6143_0_0v (fun _ => activeSpan130) n6143_0_0t6
private theorem n6143_0_0j7 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t7
private theorem n6143_0_0j8 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t8
private theorem n6143_0_0j9 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6143_0_0v (by simp) n6143_0_0t9
private theorem n6143_0_0j4 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6143_valid endpointValue6144_valid endpointPass6143_4
private theorem n6143_0_0j10 : SpanFeatureComponent (atomOwner ⟨6143,by decide⟩) 130 (⟨92021839,141557760,by decide,by decide⟩ : ℚ) (⟨136329703,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6143_valid endpointValue6144_valid endpointPass6143_10
theorem atomReplay6143 : Numerics.SpanFeatureBounds (atomOwner ⟨6143,by decide⟩) (atomSpan ⟨6143,by decide⟩) (atomLeft ⟨6143,by decide⟩) (atomRight ⟨6143,by decide⟩) := by
  have hs : atomSpan ⟨6143,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6143,by decide⟩ = (⟨92021839,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6143,by decide⟩ = (⟨136329703,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6143_0_0j0
  · exact n6143_0_0j1
  · exact n6143_0_0j2
  · exact n6143_0_0j3
  · exact n6143_0_0j4
  · exact n6143_0_0j5
  · exact n6143_0_0j6
  · exact n6143_0_0j7
  · exact n6143_0_0j8
  · exact n6143_0_0j9
  · exact n6143_0_0j10

theorem replayPart191 : CoversIndices AtomReplayed 6112 6144 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6112 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6112
  · intro h
    exact atomReplay6113
  · intro h
    exact atomReplay6114
  · intro h
    exact atomReplay6115
  · intro h
    exact atomReplay6116
  · intro h
    exact atomReplay6117
  · intro h
    exact atomReplay6118
  · intro h
    exact atomReplay6119
  · intro h
    exact atomReplay6120
  · intro h
    exact atomReplay6121
  · intro h
    exact atomReplay6122
  · intro h
    exact atomReplay6123
  · intro h
    exact atomReplay6124
  · intro h
    exact atomReplay6125
  · intro h
    exact atomReplay6126
  · intro h
    exact atomReplay6127
  · intro h
    exact atomReplay6128
  · intro h
    exact atomReplay6129
  · intro h
    exact atomReplay6130
  · intro h
    exact atomReplay6131
  · intro h
    exact atomReplay6132
  · intro h
    exact atomReplay6133
  · intro h
    exact atomReplay6134
  · intro h
    exact atomReplay6135
  · intro h
    exact atomReplay6136
  · intro h
    exact atomReplay6137
  · intro h
    exact atomReplay6138
  · intro h
    exact atomReplay6139
  · intro h
    exact atomReplay6140
  · intro h
    exact atomReplay6141
  · intro h
    exact atomReplay6142
  · intro h
    exact atomReplay6143
end Frankl.CertificateFeature
