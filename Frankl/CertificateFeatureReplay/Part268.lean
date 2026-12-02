import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part268
import Frankl.CertificateFeatureReplay.Part266
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8576_0_0j0 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t0
private theorem n8576_0_0j1 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t1
private theorem n8576_0_0j2 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t2
private theorem n8576_0_0j3 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t3
private theorem n8576_0_0j5 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t5
private theorem n8576_0_0j6 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8576_0_0v (fun _ => activeSpan134) n8576_0_0t6
private theorem n8576_0_0j7 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t7
private theorem n8576_0_0j8 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t8
private theorem n8576_0_0j9 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8576_0_0v (by simp) n8576_0_0t9
private theorem n8576_0_0j4 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8576_valid endpointValue8577_valid endpointPass8576_4
private theorem n8576_0_0j10 : SpanFeatureComponent (atomOwner ⟨8576,by decide⟩) 134 (⟨3512897,5242880,by decide,by decide⟩ : ℚ) (⟨59280787,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8576_valid endpointValue8577_valid endpointPass8576_10
theorem atomReplay8576 : Numerics.SpanFeatureBounds (atomOwner ⟨8576,by decide⟩) (atomSpan ⟨8576,by decide⟩) (atomLeft ⟨8576,by decide⟩) (atomRight ⟨8576,by decide⟩) := by
  have hs : atomSpan ⟨8576,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8576,by decide⟩ = (⟨3512897,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8576,by decide⟩ = (⟨59280787,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8576_0_0j0
  · exact n8576_0_0j1
  · exact n8576_0_0j2
  · exact n8576_0_0j3
  · exact n8576_0_0j4
  · exact n8576_0_0j5
  · exact n8576_0_0j6
  · exact n8576_0_0j7
  · exact n8576_0_0j8
  · exact n8576_0_0j9
  · exact n8576_0_0j10
private theorem n8577_0_0j0 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t0
private theorem n8577_0_0j1 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t1
private theorem n8577_0_0j2 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t2
private theorem n8577_0_0j3 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t3
private theorem n8577_0_0j5 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t5
private theorem n8577_0_0j6 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8577_0_0v (fun _ => activeSpan134) n8577_0_0t6
private theorem n8577_0_0j7 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t7
private theorem n8577_0_0j8 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t8
private theorem n8577_0_0j9 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8577_0_0v (by simp) n8577_0_0t9
private theorem n8577_0_0j4 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8577_valid endpointValue8578_valid endpointPass8577_4
private theorem n8577_0_0j10 : SpanFeatureComponent (atomOwner ⟨8577,by decide⟩) 134 (⟨59280787,88473600,by decide,by decide⟩ : ℚ) (⟨474252013,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8577_valid endpointValue8578_valid endpointPass8577_10
theorem atomReplay8577 : Numerics.SpanFeatureBounds (atomOwner ⟨8577,by decide⟩) (atomSpan ⟨8577,by decide⟩) (atomLeft ⟨8577,by decide⟩) (atomRight ⟨8577,by decide⟩) := by
  have hs : atomSpan ⟨8577,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8577,by decide⟩ = (⟨59280787,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8577,by decide⟩ = (⟨474252013,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8577_0_0j0
  · exact n8577_0_0j1
  · exact n8577_0_0j2
  · exact n8577_0_0j3
  · exact n8577_0_0j4
  · exact n8577_0_0j5
  · exact n8577_0_0j6
  · exact n8577_0_0j7
  · exact n8577_0_0j8
  · exact n8577_0_0j9
  · exact n8577_0_0j10
private theorem n8578_0_0j0 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t0
private theorem n8578_0_0j1 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t1
private theorem n8578_0_0j2 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t2
private theorem n8578_0_0j3 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t3
private theorem n8578_0_0j5 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t5
private theorem n8578_0_0j6 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8578_0_0v (fun _ => activeSpan134) n8578_0_0t6
private theorem n8578_0_0j7 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t7
private theorem n8578_0_0j8 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t8
private theorem n8578_0_0j9 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8578_0_0v (by simp) n8578_0_0t9
private theorem n8578_0_0j4 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8578_valid endpointValue8579_valid endpointPass8578_4
private theorem n8578_0_0j10 : SpanFeatureComponent (atomOwner ⟨8578,by decide⟩) 134 (⟨474252013,707788800,by decide,by decide⟩ : ℚ) (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8578_valid endpointValue8579_valid endpointPass8578_10
theorem atomReplay8578 : Numerics.SpanFeatureBounds (atomOwner ⟨8578,by decide⟩) (atomSpan ⟨8578,by decide⟩) (atomLeft ⟨8578,by decide⟩) (atomRight ⟨8578,by decide⟩) := by
  have hs : atomSpan ⟨8578,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8578,by decide⟩ = (⟨474252013,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8578,by decide⟩ = (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8578_0_0j0
  · exact n8578_0_0j1
  · exact n8578_0_0j2
  · exact n8578_0_0j3
  · exact n8578_0_0j4
  · exact n8578_0_0j5
  · exact n8578_0_0j6
  · exact n8578_0_0j7
  · exact n8578_0_0j8
  · exact n8578_0_0j9
  · exact n8578_0_0j10
private theorem n8579_0_0j0 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t0
private theorem n8579_0_0j1 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t1
private theorem n8579_0_0j2 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t2
private theorem n8579_0_0j3 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t3
private theorem n8579_0_0j5 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t5
private theorem n8579_0_0j6 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8579_0_0v (fun _ => activeSpan134) n8579_0_0t6
private theorem n8579_0_0j7 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t7
private theorem n8579_0_0j8 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t8
private theorem n8579_0_0j9 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8579_0_0v (by simp) n8579_0_0t9
private theorem n8579_0_0j4 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8579_valid endpointValue8580_valid endpointPass8579_4
private theorem n8579_0_0j10 : SpanFeatureComponent (atomOwner ⟨8579,by decide⟩) 134 (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) (⟨54891,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8579_valid endpointValue8580_valid endpointPass8579_10
theorem atomReplay8579 : Numerics.SpanFeatureBounds (atomOwner ⟨8579,by decide⟩) (atomSpan ⟨8579,by decide⟩) (atomLeft ⟨8579,by decide⟩) (atomRight ⟨8579,by decide⟩) := by
  have hs : atomSpan ⟨8579,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8579,by decide⟩ = (⟨758808101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8579,by decide⟩ = (⟨54891,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8579_0_0j0
  · exact n8579_0_0j1
  · exact n8579_0_0j2
  · exact n8579_0_0j3
  · exact n8579_0_0j4
  · exact n8579_0_0j5
  · exact n8579_0_0j6
  · exact n8579_0_0j7
  · exact n8579_0_0j8
  · exact n8579_0_0j9
  · exact n8579_0_0j10
private theorem n8580_0_0j0 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t0
private theorem n8580_0_0j1 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t1
private theorem n8580_0_0j2 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t2
private theorem n8580_0_0j3 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t3
private theorem n8580_0_0j5 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t5
private theorem n8580_0_0j6 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8580_0_0v (fun _ => activeSpan134) n8580_0_0t6
private theorem n8580_0_0j7 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t7
private theorem n8580_0_0j8 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t8
private theorem n8580_0_0j9 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8580_0_0v (by simp) n8580_0_0t9
private theorem n8580_0_0j4 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8580_valid endpointValue8581_valid endpointPass8580_4
private theorem n8580_0_0j10 : SpanFeatureComponent (atomOwner ⟨8580,by decide⟩) 134 (⟨54891,81920,by decide,by decide⟩ : ℚ) (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8580_valid endpointValue8581_valid endpointPass8580_10
theorem atomReplay8580 : Numerics.SpanFeatureBounds (atomOwner ⟨8580,by decide⟩) (atomSpan ⟨8580,by decide⟩) (atomLeft ⟨8580,by decide⟩) (atomRight ⟨8580,by decide⟩) := by
  have hs : atomSpan ⟨8580,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8580,by decide⟩ = (⟨54891,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8580,by decide⟩ = (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8580_0_0j0
  · exact n8580_0_0j1
  · exact n8580_0_0j2
  · exact n8580_0_0j3
  · exact n8580_0_0j4
  · exact n8580_0_0j5
  · exact n8580_0_0j6
  · exact n8580_0_0j7
  · exact n8580_0_0j8
  · exact n8580_0_0j9
  · exact n8580_0_0j10
private theorem n8581_0_0j0 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t0
private theorem n8581_0_0j1 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t1
private theorem n8581_0_0j2 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t2
private theorem n8581_0_0j3 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t3
private theorem n8581_0_0j5 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t5
private theorem n8581_0_0j6 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8581_0_0v (fun _ => activeSpan134) n8581_0_0t6
private theorem n8581_0_0j7 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t7
private theorem n8581_0_0j8 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t8
private theorem n8581_0_0j9 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8581_0_0v (by simp) n8581_0_0t9
private theorem n8581_0_0j4 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8581_valid endpointValue8582_valid endpointPass8581_4
private theorem n8581_0_0j10 : SpanFeatureComponent (atomOwner ⟨8581,by decide⟩) 134 (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) (⟨474264971,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8581_valid endpointValue8582_valid endpointPass8581_10
theorem atomReplay8581 : Numerics.SpanFeatureBounds (atomOwner ⟨8581,by decide⟩) (atomSpan ⟨8581,by decide⟩) (atomLeft ⟨8581,by decide⟩) (atomRight ⟨8581,by decide⟩) := by
  have hs : atomSpan ⟨8581,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8581,by decide⟩ = (⟨3794092343,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8581,by decide⟩ = (⟨474264971,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8581_0_0j0
  · exact n8581_0_0j1
  · exact n8581_0_0j2
  · exact n8581_0_0j3
  · exact n8581_0_0j4
  · exact n8581_0_0j5
  · exact n8581_0_0j6
  · exact n8581_0_0j7
  · exact n8581_0_0j8
  · exact n8581_0_0j9
  · exact n8581_0_0j10
private theorem n8582_0_0j0 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t0
private theorem n8582_0_0j1 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t1
private theorem n8582_0_0j2 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t2
private theorem n8582_0_0j3 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t3
private theorem n8582_0_0j5 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t5
private theorem n8582_0_0j6 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8582_0_0v (fun _ => activeSpan134) n8582_0_0t6
private theorem n8582_0_0j7 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t7
private theorem n8582_0_0j8 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t8
private theorem n8582_0_0j9 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8582_0_0v (by simp) n8582_0_0t9
private theorem n8582_0_0j4 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8582_valid endpointValue8583_valid endpointPass8582_4
private theorem n8582_0_0j10 : SpanFeatureComponent (atomOwner ⟨8582,by decide⟩) 134 (⟨474264971,707788800,by decide,by decide⟩ : ℚ) (⟨140524007,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8582_valid endpointValue8583_valid endpointPass8582_10
theorem atomReplay8582 : Numerics.SpanFeatureBounds (atomOwner ⟨8582,by decide⟩) (atomSpan ⟨8582,by decide⟩) (atomLeft ⟨8582,by decide⟩) (atomRight ⟨8582,by decide⟩) := by
  have hs : atomSpan ⟨8582,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8582,by decide⟩ = (⟨474264971,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8582,by decide⟩ = (⟨140524007,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8582_0_0j0
  · exact n8582_0_0j1
  · exact n8582_0_0j2
  · exact n8582_0_0j3
  · exact n8582_0_0j4
  · exact n8582_0_0j5
  · exact n8582_0_0j6
  · exact n8582_0_0j7
  · exact n8582_0_0j8
  · exact n8582_0_0j9
  · exact n8582_0_0j10
private theorem n8583_0_0j0 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t0
private theorem n8583_0_0j1 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t1
private theorem n8583_0_0j2 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t2
private theorem n8583_0_0j3 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t3
private theorem n8583_0_0j5 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t5
private theorem n8583_0_0j6 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8583_0_0v (fun _ => activeSpan134) n8583_0_0t6
private theorem n8583_0_0j7 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t7
private theorem n8583_0_0j8 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t8
private theorem n8583_0_0j9 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8583_0_0v (by simp) n8583_0_0t9
private theorem n8583_0_0j4 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8583_valid endpointValue8584_valid endpointPass8583_4
private theorem n8583_0_0j10 : SpanFeatureComponent (atomOwner ⟨8583,by decide⟩) 134 (⟨140524007,209715200,by decide,by decide⟩ : ℚ) (⟨2371361,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8583_valid endpointValue8584_valid endpointPass8583_10
theorem atomReplay8583 : Numerics.SpanFeatureBounds (atomOwner ⟨8583,by decide⟩) (atomSpan ⟨8583,by decide⟩) (atomLeft ⟨8583,by decide⟩) (atomRight ⟨8583,by decide⟩) := by
  have hs : atomSpan ⟨8583,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8583,by decide⟩ = (⟨140524007,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8583,by decide⟩ = (⟨2371361,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8583_0_0j0
  · exact n8583_0_0j1
  · exact n8583_0_0j2
  · exact n8583_0_0j3
  · exact n8583_0_0j4
  · exact n8583_0_0j5
  · exact n8583_0_0j6
  · exact n8583_0_0j7
  · exact n8583_0_0j8
  · exact n8583_0_0j9
  · exact n8583_0_0j10
private theorem n8584_0_0j0 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t0
private theorem n8584_0_0j1 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t1
private theorem n8584_0_0j2 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t2
private theorem n8584_0_0j3 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t3
private theorem n8584_0_0j5 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t5
private theorem n8584_0_0j6 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8584_0_0v (fun _ => activeSpan134) n8584_0_0t6
private theorem n8584_0_0j7 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t7
private theorem n8584_0_0j8 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t8
private theorem n8584_0_0j9 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8584_0_0v (by simp) n8584_0_0t9
private theorem n8584_0_0j4 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8584_valid endpointValue8585_valid endpointPass8584_4
private theorem n8584_0_0j10 : SpanFeatureComponent (atomOwner ⟨8584,by decide⟩) 134 (⟨2371361,3538944,by decide,by decide⟩ : ℚ) (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8584_valid endpointValue8585_valid endpointPass8584_10
theorem atomReplay8584 : Numerics.SpanFeatureBounds (atomOwner ⟨8584,by decide⟩) (atomSpan ⟨8584,by decide⟩) (atomLeft ⟨8584,by decide⟩) (atomRight ⟨8584,by decide⟩) := by
  have hs : atomSpan ⟨8584,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8584,by decide⟩ = (⟨2371361,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8584,by decide⟩ = (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8584_0_0j0
  · exact n8584_0_0j1
  · exact n8584_0_0j2
  · exact n8584_0_0j3
  · exact n8584_0_0j4
  · exact n8584_0_0j5
  · exact n8584_0_0j6
  · exact n8584_0_0j7
  · exact n8584_0_0j8
  · exact n8584_0_0j9
  · exact n8584_0_0j10
private theorem n8585_0_0j0 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t0
private theorem n8585_0_0j1 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t1
private theorem n8585_0_0j2 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t2
private theorem n8585_0_0j3 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t3
private theorem n8585_0_0j5 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t5
private theorem n8585_0_0j6 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8585_0_0v (fun _ => activeSpan134) n8585_0_0t6
private theorem n8585_0_0j7 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t7
private theorem n8585_0_0j8 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t8
private theorem n8585_0_0j9 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8585_0_0v (by simp) n8585_0_0t9
private theorem n8585_0_0j4 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8585_valid endpointValue8586_valid endpointPass8585_4
private theorem n8585_0_0j10 : SpanFeatureComponent (atomOwner ⟨8585,by decide⟩) 134 (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) (⟨17565923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8585_valid endpointValue8586_valid endpointPass8585_10
theorem atomReplay8585 : Numerics.SpanFeatureBounds (atomOwner ⟨8585,by decide⟩) (atomSpan ⟨8585,by decide⟩) (atomLeft ⟨8585,by decide⟩) (atomRight ⟨8585,by decide⟩) := by
  have hs : atomSpan ⟨8585,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8585,by decide⟩ = (⟨758841599,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8585,by decide⟩ = (⟨17565923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8585_0_0j0
  · exact n8585_0_0j1
  · exact n8585_0_0j2
  · exact n8585_0_0j3
  · exact n8585_0_0j4
  · exact n8585_0_0j5
  · exact n8585_0_0j6
  · exact n8585_0_0j7
  · exact n8585_0_0j8
  · exact n8585_0_0j9
  · exact n8585_0_0j10
private theorem n8586_0_0j0 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t0
private theorem n8586_0_0j1 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t1
private theorem n8586_0_0j2 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t2
private theorem n8586_0_0j3 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t3
private theorem n8586_0_0j5 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t5
private theorem n8586_0_0j6 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8586_0_0v (fun _ => activeSpan134) n8586_0_0t6
private theorem n8586_0_0j7 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t7
private theorem n8586_0_0j8 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t8
private theorem n8586_0_0j9 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8586_0_0v (by simp) n8586_0_0t9
private theorem n8586_0_0j4 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8586_valid endpointValue8587_valid endpointPass8586_4
private theorem n8586_0_0j10 : SpanFeatureComponent (atomOwner ⟨8586,by decide⟩) 134 (⟨17565923,26214400,by decide,by decide⟩ : ℚ) (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8586_valid endpointValue8587_valid endpointPass8586_10
theorem atomReplay8586 : Numerics.SpanFeatureBounds (atomOwner ⟨8586,by decide⟩) (atomSpan ⟨8586,by decide⟩) (atomLeft ⟨8586,by decide⟩) (atomRight ⟨8586,by decide⟩) := by
  have hs : atomSpan ⟨8586,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8586,by decide⟩ = (⟨17565923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8586,by decide⟩ = (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8586_0_0j0
  · exact n8586_0_0j1
  · exact n8586_0_0j2
  · exact n8586_0_0j3
  · exact n8586_0_0j4
  · exact n8586_0_0j5
  · exact n8586_0_0j6
  · exact n8586_0_0j7
  · exact n8586_0_0j8
  · exact n8586_0_0j9
  · exact n8586_0_0j10
private theorem n8587_0_0j0 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t0
private theorem n8587_0_0j1 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t1
private theorem n8587_0_0j2 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t2
private theorem n8587_0_0j3 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t3
private theorem n8587_0_0j5 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t5
private theorem n8587_0_0j6 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8587_0_0v (fun _ => activeSpan134) n8587_0_0t6
private theorem n8587_0_0j7 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t7
private theorem n8587_0_0j8 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t8
private theorem n8587_0_0j9 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8587_0_0v (by simp) n8587_0_0t9
private theorem n8587_0_0j4 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8587_valid endpointValue8588_valid endpointPass8587_4
private theorem n8587_0_0j10 : SpanFeatureComponent (atomOwner ⟨8587,by decide⟩) 134 (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) (⟨115793,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8587_valid endpointValue8588_valid endpointPass8587_10
theorem atomReplay8587 : Numerics.SpanFeatureBounds (atomOwner ⟨8587,by decide⟩) (atomSpan ⟨8587,by decide⟩) (atomLeft ⟨8587,by decide⟩) (atomRight ⟨8587,by decide⟩) := by
  have hs : atomSpan ⟨8587,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8587,by decide⟩ = (⟨3794271713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8587,by decide⟩ = (⟨115793,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8587_0_0j0
  · exact n8587_0_0j1
  · exact n8587_0_0j2
  · exact n8587_0_0j3
  · exact n8587_0_0j4
  · exact n8587_0_0j5
  · exact n8587_0_0j6
  · exact n8587_0_0j7
  · exact n8587_0_0j8
  · exact n8587_0_0j9
  · exact n8587_0_0j10
private theorem n8588_0_0j0 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t0
private theorem n8588_0_0j1 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t1
private theorem n8588_0_0j2 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t2
private theorem n8588_0_0j3 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t3
private theorem n8588_0_0j5 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t5
private theorem n8588_0_0j6 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8588_0_0v (fun _ => activeSpan134) n8588_0_0t6
private theorem n8588_0_0j7 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t7
private theorem n8588_0_0j8 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t8
private theorem n8588_0_0j9 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8588_0_0v (by simp) n8588_0_0t9
private theorem n8588_0_0j4 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8588_valid endpointValue8589_valid endpointPass8588_4
private theorem n8588_0_0j10 : SpanFeatureComponent (atomOwner ⟨8588,by decide⟩) 134 (⟨115793,172800,by decide,by decide⟩ : ℚ) (⟨28106217,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8588_valid endpointValue8589_valid endpointPass8588_10
theorem atomReplay8588 : Numerics.SpanFeatureBounds (atomOwner ⟨8588,by decide⟩) (atomSpan ⟨8588,by decide⟩) (atomLeft ⟨8588,by decide⟩) (atomRight ⟨8588,by decide⟩) := by
  have hs : atomSpan ⟨8588,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8588,by decide⟩ = (⟨115793,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8588,by decide⟩ = (⟨28106217,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8588_0_0j0
  · exact n8588_0_0j1
  · exact n8588_0_0j2
  · exact n8588_0_0j3
  · exact n8588_0_0j4
  · exact n8588_0_0j5
  · exact n8588_0_0j6
  · exact n8588_0_0j7
  · exact n8588_0_0j8
  · exact n8588_0_0j9
  · exact n8588_0_0j10
private theorem n8589_0_0j0 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t0
private theorem n8589_0_0j1 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t1
private theorem n8589_0_0j2 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t2
private theorem n8589_0_0j3 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t3
private theorem n8589_0_0j5 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t5
private theorem n8589_0_0j6 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8589_0_0v (fun _ => activeSpan134) n8589_0_0t6
private theorem n8589_0_0j7 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t7
private theorem n8589_0_0j8 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t8
private theorem n8589_0_0j9 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8589_0_0v (by simp) n8589_0_0t9
private theorem n8589_0_0j4 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8589_valid endpointValue8590_valid endpointPass8589_4
private theorem n8589_0_0j10 : SpanFeatureComponent (atomOwner ⟨8589,by decide⟩) 134 (⟨28106217,41943040,by decide,by decide⟩ : ℚ) (⟨94859363,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8589_valid endpointValue8590_valid endpointPass8589_10
theorem atomReplay8589 : Numerics.SpanFeatureBounds (atomOwner ⟨8589,by decide⟩) (atomSpan ⟨8589,by decide⟩) (atomLeft ⟨8589,by decide⟩) (atomRight ⟨8589,by decide⟩) := by
  have hs : atomSpan ⟨8589,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8589,by decide⟩ = (⟨28106217,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8589,by decide⟩ = (⟨94859363,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8589_0_0j0
  · exact n8589_0_0j1
  · exact n8589_0_0j2
  · exact n8589_0_0j3
  · exact n8589_0_0j4
  · exact n8589_0_0j5
  · exact n8589_0_0j6
  · exact n8589_0_0j7
  · exact n8589_0_0j8
  · exact n8589_0_0j9
  · exact n8589_0_0j10
private theorem n8590_0_0j0 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t0
private theorem n8590_0_0j1 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t1
private theorem n8590_0_0j2 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t2
private theorem n8590_0_0j3 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t3
private theorem n8590_0_0j5 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t5
private theorem n8590_0_0j6 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8590_0_0v (fun _ => activeSpan134) n8590_0_0t6
private theorem n8590_0_0j7 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t7
private theorem n8590_0_0j8 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t8
private theorem n8590_0_0j9 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8590_0_0v (by simp) n8590_0_0t9
private theorem n8590_0_0j4 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8590_valid endpointValue8591_valid endpointPass8590_4
private theorem n8590_0_0j10 : SpanFeatureComponent (atomOwner ⟨8590,by decide⟩) 134 (⟨94859363,141557760,by decide,by decide⟩ : ℚ) (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8590_valid endpointValue8591_valid endpointPass8590_10
theorem atomReplay8590 : Numerics.SpanFeatureBounds (atomOwner ⟨8590,by decide⟩) (atomSpan ⟨8590,by decide⟩) (atomLeft ⟨8590,by decide⟩) (atomRight ⟨8590,by decide⟩) := by
  have hs : atomSpan ⟨8590,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8590,by decide⟩ = (⟨94859363,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8590,by decide⟩ = (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8590_0_0j0
  · exact n8590_0_0j1
  · exact n8590_0_0j2
  · exact n8590_0_0j3
  · exact n8590_0_0j4
  · exact n8590_0_0j5
  · exact n8590_0_0j6
  · exact n8590_0_0j7
  · exact n8590_0_0j8
  · exact n8590_0_0j9
  · exact n8590_0_0j10
private theorem n8591_0_0j0 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t0
private theorem n8591_0_0j1 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t1
private theorem n8591_0_0j2 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t2
private theorem n8591_0_0j3 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t3
private theorem n8591_0_0j5 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t5
private theorem n8591_0_0j6 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8591_0_0v (fun _ => activeSpan134) n8591_0_0t6
private theorem n8591_0_0j7 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t7
private theorem n8591_0_0j8 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t8
private theorem n8591_0_0j9 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8591_0_0v (by simp) n8591_0_0t9
private theorem n8591_0_0j4 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8591_valid endpointValue8592_valid endpointPass8591_4
private theorem n8591_0_0j10 : SpanFeatureComponent (atomOwner ⟨8591,by decide⟩) 134 (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) (⟨2195861,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8591_valid endpointValue8592_valid endpointPass8591_10
theorem atomReplay8591 : Numerics.SpanFeatureBounds (atomOwner ⟨8591,by decide⟩) (atomSpan ⟨8591,by decide⟩) (atomLeft ⟨8591,by decide⟩) (atomRight ⟨8591,by decide⟩) := by
  have hs : atomSpan ⟨8591,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8591,by decide⟩ = (⟨3794410693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8591,by decide⟩ = (⟨2195861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8591_0_0j0
  · exact n8591_0_0j1
  · exact n8591_0_0j2
  · exact n8591_0_0j3
  · exact n8591_0_0j4
  · exact n8591_0_0j5
  · exact n8591_0_0j6
  · exact n8591_0_0j7
  · exact n8591_0_0j8
  · exact n8591_0_0j9
  · exact n8591_0_0j10
private theorem n8592_0_0j0 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t0
private theorem n8592_0_0j1 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t1
private theorem n8592_0_0j2 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t2
private theorem n8592_0_0j3 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t3
private theorem n8592_0_0j5 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t5
private theorem n8592_0_0j6 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8592_0_0v (fun _ => activeSpan134) n8592_0_0t6
private theorem n8592_0_0j7 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t7
private theorem n8592_0_0j8 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t8
private theorem n8592_0_0j9 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8592_0_0v (by simp) n8592_0_0t9
private theorem n8592_0_0j4 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8592_valid endpointValue8593_valid endpointPass8592_4
private theorem n8592_0_0j10 : SpanFeatureComponent (atomOwner ⟨8592,by decide⟩) 134 (⟨2195861,3276800,by decide,by decide⟩ : ℚ) (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8592_valid endpointValue8593_valid endpointPass8592_10
theorem atomReplay8592 : Numerics.SpanFeatureBounds (atomOwner ⟨8592,by decide⟩) (atomSpan ⟨8592,by decide⟩) (atomLeft ⟨8592,by decide⟩) (atomRight ⟨8592,by decide⟩) := by
  have hs : atomSpan ⟨8592,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8592,by decide⟩ = (⟨2195861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8592,by decide⟩ = (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8592_0_0j0
  · exact n8592_0_0j1
  · exact n8592_0_0j2
  · exact n8592_0_0j3
  · exact n8592_0_0j4
  · exact n8592_0_0j5
  · exact n8592_0_0j6
  · exact n8592_0_0j7
  · exact n8592_0_0j8
  · exact n8592_0_0j9
  · exact n8592_0_0j10
private theorem n8593_0_0j0 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t0
private theorem n8593_0_0j1 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t1
private theorem n8593_0_0j2 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t2
private theorem n8593_0_0j3 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t3
private theorem n8593_0_0j5 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t5
private theorem n8593_0_0j6 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8593_0_0v (fun _ => activeSpan134) n8593_0_0t6
private theorem n8593_0_0j7 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t7
private theorem n8593_0_0j8 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t8
private theorem n8593_0_0j9 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8593_0_0v (by simp) n8593_0_0t9
private theorem n8593_0_0j4 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8593_valid endpointValue8594_valid endpointPass8593_4
private theorem n8593_0_0j10 : SpanFeatureComponent (atomOwner ⟨8593,by decide⟩) 134 (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) (⟨94863121,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8593_valid endpointValue8594_valid endpointPass8593_10
theorem atomReplay8593 : Numerics.SpanFeatureBounds (atomOwner ⟨8593,by decide⟩) (atomSpan ⟨8593,by decide⟩) (atomLeft ⟨8593,by decide⟩) (atomRight ⟨8593,by decide⟩) := by
  have hs : atomSpan ⟨8593,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8593,by decide⟩ = (⟨3794485859,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8593,by decide⟩ = (⟨94863121,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8593_0_0j0
  · exact n8593_0_0j1
  · exact n8593_0_0j2
  · exact n8593_0_0j3
  · exact n8593_0_0j4
  · exact n8593_0_0j5
  · exact n8593_0_0j6
  · exact n8593_0_0j7
  · exact n8593_0_0j8
  · exact n8593_0_0j9
  · exact n8593_0_0j10
private theorem n8594_0_0j0 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t0
private theorem n8594_0_0j1 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t1
private theorem n8594_0_0j2 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t2
private theorem n8594_0_0j3 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t3
private theorem n8594_0_0j5 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t5
private theorem n8594_0_0j6 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8594_0_0v (fun _ => activeSpan134) n8594_0_0t6
private theorem n8594_0_0j7 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t7
private theorem n8594_0_0j8 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t8
private theorem n8594_0_0j9 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8594_0_0v (by simp) n8594_0_0t9
private theorem n8594_0_0j4 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8594_valid endpointValue8595_valid endpointPass8594_4
private theorem n8594_0_0j10 : SpanFeatureComponent (atomOwner ⟨8594,by decide⟩) 134 (⟨94863121,141557760,by decide,by decide⟩ : ℚ) (⟨28107887,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8594_valid endpointValue8595_valid endpointPass8594_10
theorem atomReplay8594 : Numerics.SpanFeatureBounds (atomOwner ⟨8594,by decide⟩) (atomSpan ⟨8594,by decide⟩) (atomLeft ⟨8594,by decide⟩) (atomRight ⟨8594,by decide⟩) := by
  have hs : atomSpan ⟨8594,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8594,by decide⟩ = (⟨94863121,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8594,by decide⟩ = (⟨28107887,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8594_0_0j0
  · exact n8594_0_0j1
  · exact n8594_0_0j2
  · exact n8594_0_0j3
  · exact n8594_0_0j4
  · exact n8594_0_0j5
  · exact n8594_0_0j6
  · exact n8594_0_0j7
  · exact n8594_0_0j8
  · exact n8594_0_0j9
  · exact n8594_0_0j10
private theorem n8595_0_0j0 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t0
private theorem n8595_0_0j1 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t1
private theorem n8595_0_0j2 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t2
private theorem n8595_0_0j3 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t3
private theorem n8595_0_0j5 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t5
private theorem n8595_0_0j6 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8595_0_0v (fun _ => activeSpan134) n8595_0_0t6
private theorem n8595_0_0j7 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t7
private theorem n8595_0_0j8 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t8
private theorem n8595_0_0j9 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8595_0_0v (by simp) n8595_0_0t9
private theorem n8595_0_0j4 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8595_valid endpointValue8596_valid endpointPass8595_4
private theorem n8595_0_0j10 : SpanFeatureComponent (atomOwner ⟨8595,by decide⟩) 134 (⟨28107887,41943040,by decide,by decide⟩ : ℚ) (⟨7411339,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8595_valid endpointValue8596_valid endpointPass8595_10
theorem atomReplay8595 : Numerics.SpanFeatureBounds (atomOwner ⟨8595,by decide⟩) (atomSpan ⟨8595,by decide⟩) (atomLeft ⟨8595,by decide⟩) (atomRight ⟨8595,by decide⟩) := by
  have hs : atomSpan ⟨8595,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8595,by decide⟩ = (⟨28107887,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8595,by decide⟩ = (⟨7411339,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8595_0_0j0
  · exact n8595_0_0j1
  · exact n8595_0_0j2
  · exact n8595_0_0j3
  · exact n8595_0_0j4
  · exact n8595_0_0j5
  · exact n8595_0_0j6
  · exact n8595_0_0j7
  · exact n8595_0_0j8
  · exact n8595_0_0j9
  · exact n8595_0_0j10
private theorem n8596_0_0j0 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t0
private theorem n8596_0_0j1 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t1
private theorem n8596_0_0j2 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t2
private theorem n8596_0_0j3 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t3
private theorem n8596_0_0j5 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t5
private theorem n8596_0_0j6 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8596_0_0v (fun _ => activeSpan134) n8596_0_0t6
private theorem n8596_0_0j7 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t7
private theorem n8596_0_0j8 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t8
private theorem n8596_0_0j9 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8596_0_0v (by simp) n8596_0_0t9
private theorem n8596_0_0j4 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8596_valid endpointValue8597_valid endpointPass8596_4
private theorem n8596_0_0j10 : SpanFeatureComponent (atomOwner ⟨8596,by decide⟩) 134 (⟨7411339,11059200,by decide,by decide⟩ : ℚ) (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8596_valid endpointValue8597_valid endpointPass8596_10
theorem atomReplay8596 : Numerics.SpanFeatureBounds (atomOwner ⟨8596,by decide⟩) (atomSpan ⟨8596,by decide⟩) (atomLeft ⟨8596,by decide⟩) (atomRight ⟨8596,by decide⟩) := by
  have hs : atomSpan ⟨8596,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8596,by decide⟩ = (⟨7411339,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8596,by decide⟩ = (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8596_0_0j0
  · exact n8596_0_0j1
  · exact n8596_0_0j2
  · exact n8596_0_0j3
  · exact n8596_0_0j4
  · exact n8596_0_0j5
  · exact n8596_0_0j6
  · exact n8596_0_0j7
  · exact n8596_0_0j8
  · exact n8596_0_0j9
  · exact n8596_0_0j10
private theorem n8597_0_0j0 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t0
private theorem n8597_0_0j1 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t1
private theorem n8597_0_0j2 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t2
private theorem n8597_0_0j3 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t3
private theorem n8597_0_0j5 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t5
private theorem n8597_0_0j6 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8597_0_0v (fun _ => activeSpan134) n8597_0_0t6
private theorem n8597_0_0j7 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t7
private theorem n8597_0_0j8 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t8
private theorem n8597_0_0j9 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8597_0_0v (by simp) n8597_0_0t9
private theorem n8597_0_0j4 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8597_valid endpointValue8598_valid endpointPass8597_4
private theorem n8597_0_0j10 : SpanFeatureComponent (atomOwner ⟨8597,by decide⟩) 134 (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) (⟨17568009,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8597_valid endpointValue8598_valid endpointPass8597_10
theorem atomReplay8597 : Numerics.SpanFeatureBounds (atomOwner ⟨8597,by decide⟩) (atomSpan ⟨8597,by decide⟩) (atomLeft ⟨8597,by decide⟩) (atomRight ⟨8597,by decide⟩) := by
  have hs : atomSpan ⟨8597,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8597,by decide⟩ = (⟨3794647303,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8597,by decide⟩ = (⟨17568009,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8597_0_0j0
  · exact n8597_0_0j1
  · exact n8597_0_0j2
  · exact n8597_0_0j3
  · exact n8597_0_0j4
  · exact n8597_0_0j5
  · exact n8597_0_0j6
  · exact n8597_0_0j7
  · exact n8597_0_0j8
  · exact n8597_0_0j9
  · exact n8597_0_0j10
private theorem n8598_0_0j0 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t0
private theorem n8598_0_0j1 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t1
private theorem n8598_0_0j2 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t2
private theorem n8598_0_0j3 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t3
private theorem n8598_0_0j5 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t5
private theorem n8598_0_0j6 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8598_0_0v (fun _ => activeSpan134) n8598_0_0t6
private theorem n8598_0_0j7 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t7
private theorem n8598_0_0j8 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t8
private theorem n8598_0_0j9 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8598_0_0v (by simp) n8598_0_0t9
private theorem n8598_0_0j4 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8598_valid endpointValue8599_valid endpointPass8598_4
private theorem n8598_0_0j10 : SpanFeatureComponent (atomOwner ⟨8598,by decide⟩) 134 (⟨17568009,26214400,by decide,by decide⟩ : ℚ) (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8598_valid endpointValue8599_valid endpointPass8598_10
theorem atomReplay8598 : Numerics.SpanFeatureBounds (atomOwner ⟨8598,by decide⟩) (atomSpan ⟨8598,by decide⟩) (atomLeft ⟨8598,by decide⟩) (atomRight ⟨8598,by decide⟩) := by
  have hs : atomSpan ⟨8598,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8598,by decide⟩ = (⟨17568009,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8598,by decide⟩ = (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8598_0_0j0
  · exact n8598_0_0j1
  · exact n8598_0_0j2
  · exact n8598_0_0j3
  · exact n8598_0_0j4
  · exact n8598_0_0j5
  · exact n8598_0_0j6
  · exact n8598_0_0j7
  · exact n8598_0_0j8
  · exact n8598_0_0j9
  · exact n8598_0_0j10
private theorem n8599_0_0j0 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t0
private theorem n8599_0_0j1 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t1
private theorem n8599_0_0j2 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t2
private theorem n8599_0_0j3 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t3
private theorem n8599_0_0j5 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t5
private theorem n8599_0_0j6 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8599_0_0v (fun _ => activeSpan134) n8599_0_0t6
private theorem n8599_0_0j7 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t7
private theorem n8599_0_0j8 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t8
private theorem n8599_0_0j9 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8599_0_0v (by simp) n8599_0_0t9
private theorem n8599_0_0j4 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8599_valid endpointValue8600_valid endpointPass8599_4
private theorem n8599_0_0j10 : SpanFeatureComponent (atomOwner ⟨8599,by decide⟩) 134 (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) (⟨11858681,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8599_valid endpointValue8600_valid endpointPass8599_10
theorem atomReplay8599 : Numerics.SpanFeatureBounds (atomOwner ⟨8599,by decide⟩) (atomSpan ⟨8599,by decide⟩) (atomLeft ⟨8599,by decide⟩) (atomRight ⟨8599,by decide⟩) := by
  have hs : atomSpan ⟨8599,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8599,by decide⟩ = (⟨758946697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8599,by decide⟩ = (⟨11858681,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8599_0_0j0
  · exact n8599_0_0j1
  · exact n8599_0_0j2
  · exact n8599_0_0j3
  · exact n8599_0_0j4
  · exact n8599_0_0j5
  · exact n8599_0_0j6
  · exact n8599_0_0j7
  · exact n8599_0_0j8
  · exact n8599_0_0j9
  · exact n8599_0_0j10
private theorem n8600_0_0j0 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t0
private theorem n8600_0_0j1 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t1
private theorem n8600_0_0j2 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t2
private theorem n8600_0_0j3 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t3
private theorem n8600_0_0j5 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t5
private theorem n8600_0_0j6 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8600_0_0v (fun _ => activeSpan134) n8600_0_0t6
private theorem n8600_0_0j7 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t7
private theorem n8600_0_0j8 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t8
private theorem n8600_0_0j9 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8600_0_0v (by simp) n8600_0_0t9
private theorem n8600_0_0j4 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8600_valid endpointValue8601_valid endpointPass8600_4
private theorem n8600_0_0j10 : SpanFeatureComponent (atomOwner ⟨8600,by decide⟩) 134 (⟨11858681,17694720,by decide,by decide⟩ : ℚ) (⟨140549009,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8600_valid endpointValue8601_valid endpointPass8600_10
theorem atomReplay8600 : Numerics.SpanFeatureBounds (atomOwner ⟨8600,by decide⟩) (atomSpan ⟨8600,by decide⟩) (atomLeft ⟨8600,by decide⟩) (atomRight ⟨8600,by decide⟩) := by
  have hs : atomSpan ⟨8600,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8600,by decide⟩ = (⟨11858681,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8600,by decide⟩ = (⟨140549009,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8600_0_0j0
  · exact n8600_0_0j1
  · exact n8600_0_0j2
  · exact n8600_0_0j3
  · exact n8600_0_0j4
  · exact n8600_0_0j5
  · exact n8600_0_0j6
  · exact n8600_0_0j7
  · exact n8600_0_0j8
  · exact n8600_0_0j9
  · exact n8600_0_0j10
private theorem n8601_0_0j0 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t0
private theorem n8601_0_0j1 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t1
private theorem n8601_0_0j2 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t2
private theorem n8601_0_0j3 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t3
private theorem n8601_0_0j5 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t5
private theorem n8601_0_0j6 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8601_0_0v (fun _ => activeSpan134) n8601_0_0t6
private theorem n8601_0_0j7 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t7
private theorem n8601_0_0j8 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t8
private theorem n8601_0_0j9 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8601_0_0v (by simp) n8601_0_0t9
private theorem n8601_0_0j4 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8601_valid endpointValue8602_valid endpointPass8601_4
private theorem n8601_0_0j10 : SpanFeatureComponent (atomOwner ⟨8601,by decide⟩) 134 (⟨140549009,209715200,by decide,by decide⟩ : ℚ) (⟨474358681,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8601_valid endpointValue8602_valid endpointPass8601_10
theorem atomReplay8601 : Numerics.SpanFeatureBounds (atomOwner ⟨8601,by decide⟩) (atomSpan ⟨8601,by decide⟩) (atomLeft ⟨8601,by decide⟩) (atomRight ⟨8601,by decide⟩) := by
  have hs : atomSpan ⟨8601,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8601,by decide⟩ = (⟨140549009,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8601,by decide⟩ = (⟨474358681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8601_0_0j0
  · exact n8601_0_0j1
  · exact n8601_0_0j2
  · exact n8601_0_0j3
  · exact n8601_0_0j4
  · exact n8601_0_0j5
  · exact n8601_0_0j6
  · exact n8601_0_0j7
  · exact n8601_0_0j8
  · exact n8601_0_0j9
  · exact n8601_0_0j10
private theorem n8602_0_0j0 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t0
private theorem n8602_0_0j1 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t1
private theorem n8602_0_0j2 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t2
private theorem n8602_0_0j3 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t3
private theorem n8602_0_0j5 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t5
private theorem n8602_0_0j6 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8602_0_0v (fun _ => activeSpan134) n8602_0_0t6
private theorem n8602_0_0j7 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t7
private theorem n8602_0_0j8 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t8
private theorem n8602_0_0j9 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8602_0_0v (by simp) n8602_0_0t9
private theorem n8602_0_0j4 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8602_valid endpointValue8603_valid endpointPass8602_4
private theorem n8602_0_0j10 : SpanFeatureComponent (atomOwner ⟨8602,by decide⟩) 134 (⟨474358681,707788800,by decide,by decide⟩ : ℚ) (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8602_valid endpointValue8603_valid endpointPass8602_10
theorem atomReplay8602 : Numerics.SpanFeatureBounds (atomOwner ⟨8602,by decide⟩) (atomSpan ⟨8602,by decide⟩) (atomLeft ⟨8602,by decide⟩) (atomRight ⟨8602,by decide⟩) := by
  have hs : atomSpan ⟨8602,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8602,by decide⟩ = (⟨474358681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8602,by decide⟩ = (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8602_0_0j0
  · exact n8602_0_0j1
  · exact n8602_0_0j2
  · exact n8602_0_0j3
  · exact n8602_0_0j4
  · exact n8602_0_0j5
  · exact n8602_0_0j6
  · exact n8602_0_0j7
  · exact n8602_0_0j8
  · exact n8602_0_0j9
  · exact n8602_0_0j10
private theorem n8603_0_0j0 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t0
private theorem n8603_0_0j1 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t1
private theorem n8603_0_0j2 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t2
private theorem n8603_0_0j3 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t3
private theorem n8603_0_0j5 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t5
private theorem n8603_0_0j6 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8603_0_0v (fun _ => activeSpan134) n8603_0_0t6
private theorem n8603_0_0j7 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t7
private theorem n8603_0_0j8 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t8
private theorem n8603_0_0j9 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8603_0_0v (by simp) n8603_0_0t9
private theorem n8603_0_0j4 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8603_valid endpointValue8604_valid endpointPass8603_4
private theorem n8603_0_0j10 : SpanFeatureComponent (atomOwner ⟨8603,by decide⟩) 134 (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8603_valid endpointValue8604_valid endpointPass8603_10
theorem atomReplay8603 : Numerics.SpanFeatureBounds (atomOwner ⟨8603,by decide⟩) (atomSpan ⟨8603,by decide⟩) (atomLeft ⟨8603,by decide⟩) (atomRight ⟨8603,by decide⟩) := by
  have hs : atomSpan ⟨8603,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8603,by decide⟩ = (⟨3794916529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8603,by decide⟩ = (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8603_0_0j0
  · exact n8603_0_0j1
  · exact n8603_0_0j2
  · exact n8603_0_0j3
  · exact n8603_0_0j4
  · exact n8603_0_0j5
  · exact n8603_0_0j6
  · exact n8603_0_0j7
  · exact n8603_0_0j8
  · exact n8603_0_0j9
  · exact n8603_0_0j10
private theorem n8604_0_0j0 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t0
private theorem n8604_0_0j1 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t1
private theorem n8604_0_0j2 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t2
private theorem n8604_0_0j3 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t3
private theorem n8604_0_0j5 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t5
private theorem n8604_0_0j6 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8604_0_0v (fun _ => activeSpan134) n8604_0_0t6
private theorem n8604_0_0j7 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t7
private theorem n8604_0_0j8 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t8
private theorem n8604_0_0j9 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8604_0_0v (by simp) n8604_0_0t9
private theorem n8604_0_0j4 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8604_valid endpointValue8605_valid endpointPass8604_4
private theorem n8604_0_0j10 : SpanFeatureComponent (atomOwner ⟨8604,by decide⟩) 134 (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) (⟨6863,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8604_valid endpointValue8605_valid endpointPass8604_10
theorem atomReplay8604 : Numerics.SpanFeatureBounds (atomOwner ⟨8604,by decide⟩) (atomSpan ⟨8604,by decide⟩) (atomLeft ⟨8604,by decide⟩) (atomRight ⟨8604,by decide⟩) := by
  have hs : atomSpan ⟨8604,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8604,by decide⟩ = (⟨30359523169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8604,by decide⟩ = (⟨6863,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8604_0_0j0
  · exact n8604_0_0j1
  · exact n8604_0_0j2
  · exact n8604_0_0j3
  · exact n8604_0_0j4
  · exact n8604_0_0j5
  · exact n8604_0_0j6
  · exact n8604_0_0j7
  · exact n8604_0_0j8
  · exact n8604_0_0j9
  · exact n8604_0_0j10
private theorem n8605_0_0j0 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t0
private theorem n8605_0_0j1 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t1
private theorem n8605_0_0j2 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t2
private theorem n8605_0_0j3 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t3
private theorem n8605_0_0j5 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t5
private theorem n8605_0_0j6 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8605_0_0v (fun _ => activeSpan134) n8605_0_0t6
private theorem n8605_0_0j7 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t7
private theorem n8605_0_0j8 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t8
private theorem n8605_0_0j9 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8605_0_0v (by simp) n8605_0_0t9
private theorem n8605_0_0j4 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8605_valid endpointValue8606_valid endpointPass8605_4
private theorem n8605_0_0j10 : SpanFeatureComponent (atomOwner ⟨8605,by decide⟩) 134 (⟨6863,10240,by decide,by decide⟩ : ℚ) (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8605_valid endpointValue8606_valid endpointPass8605_10
theorem atomReplay8605 : Numerics.SpanFeatureBounds (atomOwner ⟨8605,by decide⟩) (atomSpan ⟨8605,by decide⟩) (atomLeft ⟨8605,by decide⟩) (atomRight ⟨8605,by decide⟩) := by
  have hs : atomSpan ⟨8605,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8605,by decide⟩ = (⟨6863,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8605,by decide⟩ = (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8605_0_0j0
  · exact n8605_0_0j1
  · exact n8605_0_0j2
  · exact n8605_0_0j3
  · exact n8605_0_0j4
  · exact n8605_0_0j5
  · exact n8605_0_0j6
  · exact n8605_0_0j7
  · exact n8605_0_0j8
  · exact n8605_0_0j9
  · exact n8605_0_0j10
private theorem n8606_0_0j0 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t0
private theorem n8606_0_0j1 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t1
private theorem n8606_0_0j2 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t2
private theorem n8606_0_0j3 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t3
private theorem n8606_0_0j5 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t5
private theorem n8606_0_0j6 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8606_0_0v (fun _ => activeSpan134) n8606_0_0t6
private theorem n8606_0_0j7 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t7
private theorem n8606_0_0j8 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t8
private theorem n8606_0_0j9 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8606_0_0v (by simp) n8606_0_0t9
private theorem n8606_0_0j4 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8606_valid endpointValue8607_valid endpointPass8606_4
private theorem n8606_0_0j10 : SpanFeatureComponent (atomOwner ⟨8606,by decide⟩) 134 (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8606_valid endpointValue8607_valid endpointPass8606_10
theorem atomReplay8606 : Numerics.SpanFeatureBounds (atomOwner ⟨8606,by decide⟩) (atomSpan ⟨8606,by decide⟩) (atomLeft ⟨8606,by decide⟩) (atomRight ⟨8606,by decide⟩) := by
  have hs : atomSpan ⟨8606,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8606,by decide⟩ = (⟨30359910239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8606,by decide⟩ = (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8606_0_0j0
  · exact n8606_0_0j1
  · exact n8606_0_0j2
  · exact n8606_0_0j3
  · exact n8606_0_0j4
  · exact n8606_0_0j5
  · exact n8606_0_0j6
  · exact n8606_0_0j7
  · exact n8606_0_0j8
  · exact n8606_0_0j9
  · exact n8606_0_0j10
private theorem n8607_0_0j0 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t0
private theorem n8607_0_0j1 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t1
private theorem n8607_0_0j2 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t2
private theorem n8607_0_0j3 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t3
private theorem n8607_0_0j5 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t5
private theorem n8607_0_0j6 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8607_0_0v (fun _ => activeSpan134) n8607_0_0t6
private theorem n8607_0_0j7 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t7
private theorem n8607_0_0j8 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t8
private theorem n8607_0_0j9 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8607_0_0v (by simp) n8607_0_0t9
private theorem n8607_0_0j4 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8607_valid endpointValue8608_valid endpointPass8607_4
private theorem n8607_0_0j10 : SpanFeatureComponent (atomOwner ⟨8607,by decide⟩) 134 (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8607_valid endpointValue8608_valid endpointPass8607_10
theorem atomReplay8607 : Numerics.SpanFeatureBounds (atomOwner ⟨8607,by decide⟩) (atomSpan ⟨8607,by decide⟩) (atomLeft ⟨8607,by decide⟩) (atomRight ⟨8607,by decide⟩) := by
  have hs : atomSpan ⟨8607,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8607,by decide⟩ = (⟨759002659,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8607,by decide⟩ = (⟨1124455711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8607_0_0j0
  · exact n8607_0_0j1
  · exact n8607_0_0j2
  · exact n8607_0_0j3
  · exact n8607_0_0j4
  · exact n8607_0_0j5
  · exact n8607_0_0j6
  · exact n8607_0_0j7
  · exact n8607_0_0j8
  · exact n8607_0_0j9
  · exact n8607_0_0j10

theorem replayPart268 : CoversIndices AtomReplayed 8576 8608 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8576 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8576
  · intro h
    exact atomReplay8577
  · intro h
    exact atomReplay8578
  · intro h
    exact atomReplay8579
  · intro h
    exact atomReplay8580
  · intro h
    exact atomReplay8581
  · intro h
    exact atomReplay8582
  · intro h
    exact atomReplay8583
  · intro h
    exact atomReplay8584
  · intro h
    exact atomReplay8585
  · intro h
    exact atomReplay8586
  · intro h
    exact atomReplay8587
  · intro h
    exact atomReplay8588
  · intro h
    exact atomReplay8589
  · intro h
    exact atomReplay8590
  · intro h
    exact atomReplay8591
  · intro h
    exact atomReplay8592
  · intro h
    exact atomReplay8593
  · intro h
    exact atomReplay8594
  · intro h
    exact atomReplay8595
  · intro h
    exact atomReplay8596
  · intro h
    exact atomReplay8597
  · intro h
    exact atomReplay8598
  · intro h
    exact atomReplay8599
  · intro h
    exact atomReplay8600
  · intro h
    exact atomReplay8601
  · intro h
    exact atomReplay8602
  · intro h
    exact atomReplay8603
  · intro h
    exact atomReplay8604
  · intro h
    exact atomReplay8605
  · intro h
    exact atomReplay8606
  · intro h
    exact atomReplay8607
end Frankl.CertificateFeature
