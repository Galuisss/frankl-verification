import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part048
import Frankl.CertificateFeatureReplay.Part046
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1536_0_0j0 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t0
private theorem n1536_0_0j1 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t1
private theorem n1536_0_0j2 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t2
private theorem n1536_0_0j3 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t3
private theorem n1536_0_0j5 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t5
private theorem n1536_0_0j6 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1536_0_0v (fun _ => activeSpan122) n1536_0_0t6
private theorem n1536_0_0j7 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t7
private theorem n1536_0_0j8 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t8
private theorem n1536_0_0j9 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1536_0_0v (by simp) n1536_0_0t9
private theorem n1536_0_0j4 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1536_valid endpointValue1537_valid endpointPass1536_4
private theorem n1536_0_0j10 : SpanFeatureComponent (atomOwner ⟨1536,by decide⟩) 122 (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) (⟨54183169,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1536_valid endpointValue1537_valid endpointPass1536_10
theorem atomReplay1536 : Numerics.SpanFeatureBounds (atomOwner ⟨1536,by decide⟩) (atomSpan ⟨1536,by decide⟩) (atomLeft ⟨1536,by decide⟩) (atomRight ⟨1536,by decide⟩) := by
  have hs : atomSpan ⟨1536,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1536,by decide⟩ = (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1536,by decide⟩ = (⟨54183169,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1536_0_0j0
  · exact n1536_0_0j1
  · exact n1536_0_0j2
  · exact n1536_0_0j3
  · exact n1536_0_0j4
  · exact n1536_0_0j5
  · exact n1536_0_0j6
  · exact n1536_0_0j7
  · exact n1536_0_0j8
  · exact n1536_0_0j9
  · exact n1536_0_0j10
private theorem n1537_0_0j0 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t0
private theorem n1537_0_0j1 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t1
private theorem n1537_0_0j2 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t2
private theorem n1537_0_0j3 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t3
private theorem n1537_0_0j5 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t5
private theorem n1537_0_0j6 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1537_0_0v (fun _ => activeSpan122) n1537_0_0t6
private theorem n1537_0_0j7 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t7
private theorem n1537_0_0j8 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t8
private theorem n1537_0_0j9 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1537_0_0v (by simp) n1537_0_0t9
private theorem n1537_0_0j4 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1537_valid endpointValue1538_valid endpointPass1537_4
private theorem n1537_0_0j10 : SpanFeatureComponent (atomOwner ⟨1537,by decide⟩) 122 (⟨54183169,88473600,by decide,by decide⟩ : ℚ) (⟨128438273,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1537_valid endpointValue1538_valid endpointPass1537_10
theorem atomReplay1537 : Numerics.SpanFeatureBounds (atomOwner ⟨1537,by decide⟩) (atomSpan ⟨1537,by decide⟩) (atomLeft ⟨1537,by decide⟩) (atomRight ⟨1537,by decide⟩) := by
  have hs : atomSpan ⟨1537,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1537,by decide⟩ = (⟨54183169,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1537,by decide⟩ = (⟨128438273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1537_0_0j0
  · exact n1537_0_0j1
  · exact n1537_0_0j2
  · exact n1537_0_0j3
  · exact n1537_0_0j4
  · exact n1537_0_0j5
  · exact n1537_0_0j6
  · exact n1537_0_0j7
  · exact n1537_0_0j8
  · exact n1537_0_0j9
  · exact n1537_0_0j10
private theorem n1538_0_0j0 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t0
private theorem n1538_0_0j1 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t1
private theorem n1538_0_0j2 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t2
private theorem n1538_0_0j3 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t3
private theorem n1538_0_0j5 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t5
private theorem n1538_0_0j6 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1538_0_0v (fun _ => activeSpan122) n1538_0_0t6
private theorem n1538_0_0j7 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t7
private theorem n1538_0_0j8 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t8
private theorem n1538_0_0j9 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1538_0_0v (by simp) n1538_0_0t9
private theorem n1538_0_0j4 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1538_valid endpointValue1539_valid endpointPass1538_4
private theorem n1538_0_0j10 : SpanFeatureComponent (atomOwner ⟨1538,by decide⟩) 122 (⟨128438273,209715200,by decide,by decide⟩ : ℚ) (⟨433492993,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1538_valid endpointValue1539_valid endpointPass1538_10
theorem atomReplay1538 : Numerics.SpanFeatureBounds (atomOwner ⟨1538,by decide⟩) (atomSpan ⟨1538,by decide⟩) (atomLeft ⟨1538,by decide⟩) (atomRight ⟨1538,by decide⟩) := by
  have hs : atomSpan ⟨1538,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1538,by decide⟩ = (⟨128438273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1538,by decide⟩ = (⟨433492993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1538_0_0j0
  · exact n1538_0_0j1
  · exact n1538_0_0j2
  · exact n1538_0_0j3
  · exact n1538_0_0j4
  · exact n1538_0_0j5
  · exact n1538_0_0j6
  · exact n1538_0_0j7
  · exact n1538_0_0j8
  · exact n1538_0_0j9
  · exact n1538_0_0j10
private theorem n1539_0_0j0 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t0
private theorem n1539_0_0j1 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t1
private theorem n1539_0_0j2 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t2
private theorem n1539_0_0j3 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t3
private theorem n1539_0_0j5 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t5
private theorem n1539_0_0j6 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1539_0_0v (fun _ => activeSpan122) n1539_0_0t6
private theorem n1539_0_0j7 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t7
private theorem n1539_0_0j8 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t8
private theorem n1539_0_0j9 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1539_0_0v (by simp) n1539_0_0t9
private theorem n1539_0_0j4 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1539_valid endpointValue1540_valid endpointPass1539_4
private theorem n1539_0_0j10 : SpanFeatureComponent (atomOwner ⟨1539,by decide⟩) 122 (⟨433492993,707788800,by decide,by decide⟩ : ℚ) (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1539_valid endpointValue1540_valid endpointPass1539_10
theorem atomReplay1539 : Numerics.SpanFeatureBounds (atomOwner ⟨1539,by decide⟩) (atomSpan ⟨1539,by decide⟩) (atomLeft ⟨1539,by decide⟩) (atomRight ⟨1539,by decide⟩) := by
  have hs : atomSpan ⟨1539,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1539,by decide⟩ = (⟨433492993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1539,by decide⟩ = (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1539_0_0j0
  · exact n1539_0_0j1
  · exact n1539_0_0j2
  · exact n1539_0_0j3
  · exact n1539_0_0j4
  · exact n1539_0_0j5
  · exact n1539_0_0j6
  · exact n1539_0_0j7
  · exact n1539_0_0j8
  · exact n1539_0_0j9
  · exact n1539_0_0j10
private theorem n1540_0_0j0 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t0
private theorem n1540_0_0j1 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t1
private theorem n1540_0_0j2 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t2
private theorem n1540_0_0j3 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t3
private theorem n1540_0_0j5 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t5
private theorem n1540_0_0j6 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1540_0_0v (fun _ => activeSpan122) n1540_0_0t6
private theorem n1540_0_0j7 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t7
private theorem n1540_0_0j8 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t8
private theorem n1540_0_0j9 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1540_0_0v (by simp) n1540_0_0t9
private theorem n1540_0_0j4 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1540_valid endpointValue1541_valid endpointPass1540_4
private theorem n1540_0_0j10 : SpanFeatureComponent (atomOwner ⟨1540,by decide⟩) 122 (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) (⟨49,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1540_valid endpointValue1541_valid endpointPass1540_10
theorem atomReplay1540 : Numerics.SpanFeatureBounds (atomOwner ⟨1540,by decide⟩) (atomSpan ⟨1540,by decide⟩) (atomLeft ⟨1540,by decide⟩) (atomRight ⟨1540,by decide⟩) := by
  have hs : atomSpan ⟨1540,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1540,by decide⟩ = (⟨3468054529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1540,by decide⟩ = (⟨49,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1540_0_0j0
  · exact n1540_0_0j1
  · exact n1540_0_0j2
  · exact n1540_0_0j3
  · exact n1540_0_0j4
  · exact n1540_0_0j5
  · exact n1540_0_0j6
  · exact n1540_0_0j7
  · exact n1540_0_0j8
  · exact n1540_0_0j9
  · exact n1540_0_0j10
private theorem n1541_0_0j0 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t0
private theorem n1541_0_0j1 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t1
private theorem n1541_0_0j2 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t2
private theorem n1541_0_0j3 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t3
private theorem n1541_0_0j5 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t5
private theorem n1541_0_0j6 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1541_0_0v (fun _ => activeSpan122) n1541_0_0t6
private theorem n1541_0_0j7 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t7
private theorem n1541_0_0j8 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t8
private theorem n1541_0_0j9 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1541_0_0v (by simp) n1541_0_0t9
private theorem n1541_0_0j4 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1541_valid endpointValue1542_valid endpointPass1541_4
private theorem n1541_0_0j10 : SpanFeatureComponent (atomOwner ⟨1541,by decide⟩) 122 (⟨49,80,by decide,by decide⟩ : ℚ) (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1541_valid endpointValue1542_valid endpointPass1541_10
theorem atomReplay1541 : Numerics.SpanFeatureBounds (atomOwner ⟨1541,by decide⟩) (atomSpan ⟨1541,by decide⟩) (atomLeft ⟨1541,by decide⟩) (atomRight ⟨1541,by decide⟩) := by
  have hs : atomSpan ⟨1541,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1541,by decide⟩ = (⟨49,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1541,by decide⟩ = (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1541_0_0j0
  · exact n1541_0_0j1
  · exact n1541_0_0j2
  · exact n1541_0_0j3
  · exact n1541_0_0j4
  · exact n1541_0_0j5
  · exact n1541_0_0j6
  · exact n1541_0_0j7
  · exact n1541_0_0j8
  · exact n1541_0_0j9
  · exact n1541_0_0j10
private theorem n1542_0_0j0 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t0
private theorem n1542_0_0j1 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t1
private theorem n1542_0_0j2 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t2
private theorem n1542_0_0j3 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t3
private theorem n1542_0_0j5 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t5
private theorem n1542_0_0j6 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1542_0_0v (fun _ => activeSpan122) n1542_0_0t6
private theorem n1542_0_0j7 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t7
private theorem n1542_0_0j8 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t8
private theorem n1542_0_0j9 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1542_0_0v (by simp) n1542_0_0t9
private theorem n1542_0_0j4 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1542_valid endpointValue1543_valid endpointPass1542_4
private theorem n1542_0_0j10 : SpanFeatureComponent (atomOwner ⟨1542,by decide⟩) 122 (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) (⟨433548287,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1542_valid endpointValue1543_valid endpointPass1542_10
theorem atomReplay1542 : Numerics.SpanFeatureBounds (atomOwner ⟨1542,by decide⟩) (atomSpan ⟨1542,by decide⟩) (atomLeft ⟨1542,by decide⟩) (atomRight ⟨1542,by decide⟩) := by
  have hs : atomSpan ⟨1542,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1542,by decide⟩ = (⟨3468275711,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1542,by decide⟩ = (⟨433548287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1542_0_0j0
  · exact n1542_0_0j1
  · exact n1542_0_0j2
  · exact n1542_0_0j3
  · exact n1542_0_0j4
  · exact n1542_0_0j5
  · exact n1542_0_0j6
  · exact n1542_0_0j7
  · exact n1542_0_0j8
  · exact n1542_0_0j9
  · exact n1542_0_0j10
private theorem n1543_0_0j0 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t0
private theorem n1543_0_0j1 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t1
private theorem n1543_0_0j2 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t2
private theorem n1543_0_0j3 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t3
private theorem n1543_0_0j5 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t5
private theorem n1543_0_0j6 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1543_0_0v (fun _ => activeSpan122) n1543_0_0t6
private theorem n1543_0_0j7 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t7
private theorem n1543_0_0j8 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t8
private theorem n1543_0_0j9 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1543_0_0v (by simp) n1543_0_0t9
private theorem n1543_0_0j4 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1543_valid endpointValue1544_valid endpointPass1543_4
private theorem n1543_0_0j10 : SpanFeatureComponent (atomOwner ⟨1543,by decide⟩) 122 (⟨433548287,707788800,by decide,by decide⟩ : ℚ) (⟨128462847,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1543_valid endpointValue1544_valid endpointPass1543_10
theorem atomReplay1543 : Numerics.SpanFeatureBounds (atomOwner ⟨1543,by decide⟩) (atomSpan ⟨1543,by decide⟩) (atomLeft ⟨1543,by decide⟩) (atomRight ⟨1543,by decide⟩) := by
  have hs : atomSpan ⟨1543,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1543,by decide⟩ = (⟨433548287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1543,by decide⟩ = (⟨128462847,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1543_0_0j0
  · exact n1543_0_0j1
  · exact n1543_0_0j2
  · exact n1543_0_0j3
  · exact n1543_0_0j4
  · exact n1543_0_0j5
  · exact n1543_0_0j6
  · exact n1543_0_0j7
  · exact n1543_0_0j8
  · exact n1543_0_0j9
  · exact n1543_0_0j10
private theorem n1544_0_0j0 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t0
private theorem n1544_0_0j1 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t1
private theorem n1544_0_0j2 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t2
private theorem n1544_0_0j3 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t3
private theorem n1544_0_0j5 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t5
private theorem n1544_0_0j6 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1544_0_0v (fun _ => activeSpan122) n1544_0_0t6
private theorem n1544_0_0j7 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t7
private theorem n1544_0_0j8 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t8
private theorem n1544_0_0j9 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1544_0_0v (by simp) n1544_0_0t9
private theorem n1544_0_0j4 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1544_valid endpointValue1545_valid endpointPass1544_4
private theorem n1544_0_0j10 : SpanFeatureComponent (atomOwner ⟨1544,by decide⟩) 122 (⟨128462847,209715200,by decide,by decide⟩ : ℚ) (⟨54196991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1544_valid endpointValue1545_valid endpointPass1544_10
theorem atomReplay1544 : Numerics.SpanFeatureBounds (atomOwner ⟨1544,by decide⟩) (atomSpan ⟨1544,by decide⟩) (atomLeft ⟨1544,by decide⟩) (atomRight ⟨1544,by decide⟩) := by
  have hs : atomSpan ⟨1544,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1544,by decide⟩ = (⟨128462847,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1544,by decide⟩ = (⟨54196991,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1544_0_0j0
  · exact n1544_0_0j1
  · exact n1544_0_0j2
  · exact n1544_0_0j3
  · exact n1544_0_0j4
  · exact n1544_0_0j5
  · exact n1544_0_0j6
  · exact n1544_0_0j7
  · exact n1544_0_0j8
  · exact n1544_0_0j9
  · exact n1544_0_0j10
private theorem n1545_0_0j0 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t0
private theorem n1545_0_0j1 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t1
private theorem n1545_0_0j2 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t2
private theorem n1545_0_0j3 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t3
private theorem n1545_0_0j5 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t5
private theorem n1545_0_0j6 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1545_0_0v (fun _ => activeSpan122) n1545_0_0t6
private theorem n1545_0_0j7 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t7
private theorem n1545_0_0j8 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t8
private theorem n1545_0_0j9 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1545_0_0v (by simp) n1545_0_0t9
private theorem n1545_0_0j4 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1545_valid endpointValue1546_valid endpointPass1545_4
private theorem n1545_0_0j10 : SpanFeatureComponent (atomOwner ⟨1545,by decide⟩) 122 (⟨54196991,88473600,by decide,by decide⟩ : ℚ) (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1545_valid endpointValue1546_valid endpointPass1545_10
theorem atomReplay1545 : Numerics.SpanFeatureBounds (atomOwner ⟨1545,by decide⟩) (atomSpan ⟨1545,by decide⟩) (atomLeft ⟨1545,by decide⟩) (atomRight ⟨1545,by decide⟩) := by
  have hs : atomSpan ⟨1545,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1545,by decide⟩ = (⟨54196991,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1545,by decide⟩ = (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1545_0_0j0
  · exact n1545_0_0j1
  · exact n1545_0_0j2
  · exact n1545_0_0j3
  · exact n1545_0_0j4
  · exact n1545_0_0j5
  · exact n1545_0_0j6
  · exact n1545_0_0j7
  · exact n1545_0_0j8
  · exact n1545_0_0j9
  · exact n1545_0_0j10
private theorem n1546_0_0j0 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t0
private theorem n1546_0_0j1 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t1
private theorem n1546_0_0j2 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t2
private theorem n1546_0_0j3 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t3
private theorem n1546_0_0j5 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t5
private theorem n1546_0_0j6 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1546_0_0v (fun _ => activeSpan122) n1546_0_0t6
private theorem n1546_0_0j7 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t7
private theorem n1546_0_0j8 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t8
private theorem n1546_0_0j9 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1546_0_0v (by simp) n1546_0_0t9
private theorem n1546_0_0j4 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1546_valid endpointValue1547_valid endpointPass1546_4
private theorem n1546_0_0j10 : SpanFeatureComponent (atomOwner ⟨1546,by decide⟩) 122 (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) (⟨16059391,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1546_valid endpointValue1547_valid endpointPass1546_10
theorem atomReplay1546 : Numerics.SpanFeatureBounds (atomOwner ⟨1546,by decide⟩) (atomSpan ⟨1546,by decide⟩) (atomLeft ⟨1546,by decide⟩) (atomRight ⟨1546,by decide⟩) := by
  have hs : atomSpan ⟨1546,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1546,by decide⟩ = (⟨693743591,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1546,by decide⟩ = (⟨16059391,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1546_0_0j0
  · exact n1546_0_0j1
  · exact n1546_0_0j2
  · exact n1546_0_0j3
  · exact n1546_0_0j4
  · exact n1546_0_0j5
  · exact n1546_0_0j6
  · exact n1546_0_0j7
  · exact n1546_0_0j8
  · exact n1546_0_0j9
  · exact n1546_0_0j10
private theorem n1547_0_0j0 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t0
private theorem n1547_0_0j1 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t1
private theorem n1547_0_0j2 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t2
private theorem n1547_0_0j3 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t3
private theorem n1547_0_0j5 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t5
private theorem n1547_0_0j6 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1547_0_0v (fun _ => activeSpan122) n1547_0_0t6
private theorem n1547_0_0j7 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t7
private theorem n1547_0_0j8 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t8
private theorem n1547_0_0j9 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1547_0_0v (by simp) n1547_0_0t9
private theorem n1547_0_0j4 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1547_valid endpointValue1548_valid endpointPass1547_4
private theorem n1547_0_0j10 : SpanFeatureComponent (atomOwner ⟨1547,by decide⟩) 122 (⟨16059391,26214400,by decide,by decide⟩ : ℚ) (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1547_valid endpointValue1548_valid endpointPass1547_10
theorem atomReplay1547 : Numerics.SpanFeatureBounds (atomOwner ⟨1547,by decide⟩) (atomSpan ⟨1547,by decide⟩) (atomLeft ⟨1547,by decide⟩) (atomRight ⟨1547,by decide⟩) := by
  have hs : atomSpan ⟨1547,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1547,by decide⟩ = (⟨16059391,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1547,by decide⟩ = (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1547_0_0j0
  · exact n1547_0_0j1
  · exact n1547_0_0j2
  · exact n1547_0_0j3
  · exact n1547_0_0j4
  · exact n1547_0_0j5
  · exact n1547_0_0j6
  · exact n1547_0_0j7
  · exact n1547_0_0j8
  · exact n1547_0_0j9
  · exact n1547_0_0j10
private theorem n1548_0_0j0 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t0
private theorem n1548_0_0j1 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t1
private theorem n1548_0_0j2 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t2
private theorem n1548_0_0j3 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t3
private theorem n1548_0_0j5 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t5
private theorem n1548_0_0j6 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1548_0_0v (fun _ => activeSpan122) n1548_0_0t6
private theorem n1548_0_0j7 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t7
private theorem n1548_0_0j8 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t8
private theorem n1548_0_0j9 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1548_0_0v (by simp) n1548_0_0t9
private theorem n1548_0_0j4 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1548_valid endpointValue1549_valid endpointPass1548_4
private theorem n1548_0_0j10 : SpanFeatureComponent (atomOwner ⟨1548,by decide⟩) 122 (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) (⟨6775487,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1548_valid endpointValue1549_valid endpointPass1548_10
theorem atomReplay1548 : Numerics.SpanFeatureBounds (atomOwner ⟨1548,by decide⟩) (atomSpan ⟨1548,by decide⟩) (atomLeft ⟨1548,by decide⟩) (atomRight ⟨1548,by decide⟩) := by
  have hs : atomSpan ⟨1548,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1548,by decide⟩ = (⟨3468938921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1548,by decide⟩ = (⟨6775487,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1548_0_0j0
  · exact n1548_0_0j1
  · exact n1548_0_0j2
  · exact n1548_0_0j3
  · exact n1548_0_0j4
  · exact n1548_0_0j5
  · exact n1548_0_0j6
  · exact n1548_0_0j7
  · exact n1548_0_0j8
  · exact n1548_0_0j9
  · exact n1548_0_0j10
private theorem n1549_0_0j0 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t0
private theorem n1549_0_0j1 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t1
private theorem n1549_0_0j2 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t2
private theorem n1549_0_0j3 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t3
private theorem n1549_0_0j5 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t5
private theorem n1549_0_0j6 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1549_0_0v (fun _ => activeSpan122) n1549_0_0t6
private theorem n1549_0_0j7 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t7
private theorem n1549_0_0j8 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t8
private theorem n1549_0_0j9 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1549_0_0v (by simp) n1549_0_0t9
private theorem n1549_0_0j4 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1549_valid endpointValue1550_valid endpointPass1549_4
private theorem n1549_0_0j10 : SpanFeatureComponent (atomOwner ⟨1549,by decide⟩) 122 (⟨6775487,11059200,by decide,by decide⟩ : ℚ) (⟨128487397,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1549_valid endpointValue1550_valid endpointPass1549_10
theorem atomReplay1549 : Numerics.SpanFeatureBounds (atomOwner ⟨1549,by decide⟩) (atomSpan ⟨1549,by decide⟩) (atomLeft ⟨1549,by decide⟩) (atomRight ⟨1549,by decide⟩) := by
  have hs : atomSpan ⟨1549,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1549,by decide⟩ = (⟨6775487,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1549,by decide⟩ = (⟨128487397,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1549_0_0j0
  · exact n1549_0_0j1
  · exact n1549_0_0j2
  · exact n1549_0_0j3
  · exact n1549_0_0j4
  · exact n1549_0_0j5
  · exact n1549_0_0j6
  · exact n1549_0_0j7
  · exact n1549_0_0j8
  · exact n1549_0_0j9
  · exact n1549_0_0j10
private theorem n1550_0_0j0 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t0
private theorem n1550_0_0j1 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t1
private theorem n1550_0_0j2 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t2
private theorem n1550_0_0j3 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t3
private theorem n1550_0_0j5 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t5
private theorem n1550_0_0j6 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1550_0_0v (fun _ => activeSpan122) n1550_0_0t6
private theorem n1550_0_0j7 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t7
private theorem n1550_0_0j8 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t8
private theorem n1550_0_0j9 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1550_0_0v (by simp) n1550_0_0t9
private theorem n1550_0_0j4 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1550_valid endpointValue1551_valid endpointPass1550_4
private theorem n1550_0_0j10 : SpanFeatureComponent (atomOwner ⟨1550,by decide⟩) 122 (⟨128487397,209715200,by decide,by decide⟩ : ℚ) (⟨86731751,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1550_valid endpointValue1551_valid endpointPass1550_10
theorem atomReplay1550 : Numerics.SpanFeatureBounds (atomOwner ⟨1550,by decide⟩) (atomSpan ⟨1550,by decide⟩) (atomLeft ⟨1550,by decide⟩) (atomRight ⟨1550,by decide⟩) := by
  have hs : atomSpan ⟨1550,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1550,by decide⟩ = (⟨128487397,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1550,by decide⟩ = (⟨86731751,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1550_0_0j0
  · exact n1550_0_0j1
  · exact n1550_0_0j2
  · exact n1550_0_0j3
  · exact n1550_0_0j4
  · exact n1550_0_0j5
  · exact n1550_0_0j6
  · exact n1550_0_0j7
  · exact n1550_0_0j8
  · exact n1550_0_0j9
  · exact n1550_0_0j10
private theorem n1551_0_0j0 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t0
private theorem n1551_0_0j1 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t1
private theorem n1551_0_0j2 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t2
private theorem n1551_0_0j3 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t3
private theorem n1551_0_0j5 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t5
private theorem n1551_0_0j6 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1551_0_0v (fun _ => activeSpan122) n1551_0_0t6
private theorem n1551_0_0j7 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t7
private theorem n1551_0_0j8 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t8
private theorem n1551_0_0j9 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1551_0_0v (by simp) n1551_0_0t9
private theorem n1551_0_0j4 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1551_valid endpointValue1552_valid endpointPass1551_4
private theorem n1551_0_0j10 : SpanFeatureComponent (atomOwner ⟨1551,by decide⟩) 122 (⟨86731751,141557760,by decide,by decide⟩ : ℚ) (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1551_valid endpointValue1552_valid endpointPass1551_10
theorem atomReplay1551 : Numerics.SpanFeatureBounds (atomOwner ⟨1551,by decide⟩) (atomSpan ⟨1551,by decide⟩) (atomLeft ⟨1551,by decide⟩) (atomRight ⟨1551,by decide⟩) := by
  have hs : atomSpan ⟨1551,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1551,by decide⟩ = (⟨86731751,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1551,by decide⟩ = (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1551_0_0j0
  · exact n1551_0_0j1
  · exact n1551_0_0j2
  · exact n1551_0_0j3
  · exact n1551_0_0j4
  · exact n1551_0_0j5
  · exact n1551_0_0j6
  · exact n1551_0_0j7
  · exact n1551_0_0j8
  · exact n1551_0_0j9
  · exact n1551_0_0j10
private theorem n1552_0_0j0 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t0
private theorem n1552_0_0j1 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t1
private theorem n1552_0_0j2 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t2
private theorem n1552_0_0j3 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t3
private theorem n1552_0_0j5 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t5
private theorem n1552_0_0j6 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1552_0_0v (fun _ => activeSpan122) n1552_0_0t6
private theorem n1552_0_0j7 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t7
private theorem n1552_0_0j8 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t8
private theorem n1552_0_0j9 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1552_0_0v (by simp) n1552_0_0t9
private theorem n1552_0_0j4 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1552_valid endpointValue1553_valid endpointPass1552_4
private theorem n1552_0_0j10 : SpanFeatureComponent (atomOwner ⟨1552,by decide⟩) 122 (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) (⟨2007807,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1552_valid endpointValue1553_valid endpointPass1552_10
theorem atomReplay1552 : Numerics.SpanFeatureBounds (atomOwner ⟨1552,by decide⟩) (atomSpan ⟨1552,by decide⟩) (atomLeft ⟨1552,by decide⟩) (atomRight ⟨1552,by decide⟩) := by
  have hs : atomSpan ⟨1552,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1552,by decide⟩ = (⟨3469380301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1552,by decide⟩ = (⟨2007807,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1552_0_0j0
  · exact n1552_0_0j1
  · exact n1552_0_0j2
  · exact n1552_0_0j3
  · exact n1552_0_0j4
  · exact n1552_0_0j5
  · exact n1552_0_0j6
  · exact n1552_0_0j7
  · exact n1552_0_0j8
  · exact n1552_0_0j9
  · exact n1552_0_0j10
private theorem n1553_0_0j0 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t0
private theorem n1553_0_0j1 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t1
private theorem n1553_0_0j2 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t2
private theorem n1553_0_0j3 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t3
private theorem n1553_0_0j5 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t5
private theorem n1553_0_0j6 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1553_0_0v (fun _ => activeSpan122) n1553_0_0t6
private theorem n1553_0_0j7 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t7
private theorem n1553_0_0j8 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t8
private theorem n1553_0_0j9 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1553_0_0v (by simp) n1553_0_0t9
private theorem n1553_0_0j4 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1553_valid endpointValue1554_valid endpointPass1553_4
private theorem n1553_0_0j10 : SpanFeatureComponent (atomOwner ⟨1553,by decide⟩) 122 (⟨2007807,3276800,by decide,by decide⟩ : ℚ) (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1553_valid endpointValue1554_valid endpointPass1553_10
theorem atomReplay1553 : Numerics.SpanFeatureBounds (atomOwner ⟨1553,by decide⟩) (atomSpan ⟨1553,by decide⟩) (atomLeft ⟨1553,by decide⟩) (atomRight ⟨1553,by decide⟩) := by
  have hs : atomSpan ⟨1553,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1553,by decide⟩ = (⟨2007807,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1553,by decide⟩ = (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1553_0_0j0
  · exact n1553_0_0j1
  · exact n1553_0_0j2
  · exact n1553_0_0j3
  · exact n1553_0_0j4
  · exact n1553_0_0j5
  · exact n1553_0_0j6
  · exact n1553_0_0j7
  · exact n1553_0_0j8
  · exact n1553_0_0j9
  · exact n1553_0_0j10
private theorem n1554_0_0j0 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t0
private theorem n1554_0_0j1 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t1
private theorem n1554_0_0j2 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t2
private theorem n1554_0_0j3 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t3
private theorem n1554_0_0j5 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t5
private theorem n1554_0_0j6 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1554_0_0v (fun _ => activeSpan122) n1554_0_0t6
private theorem n1554_0_0j7 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t7
private theorem n1554_0_0j8 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t8
private theorem n1554_0_0j9 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1554_0_0v (by simp) n1554_0_0t9
private theorem n1554_0_0j4 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1554_valid endpointValue1555_valid endpointPass1554_4
private theorem n1554_0_0j10 : SpanFeatureComponent (atomOwner ⟨1554,by decide⟩) 122 (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) (⟨433713833,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1554_valid endpointValue1555_valid endpointPass1554_10
theorem atomReplay1554 : Numerics.SpanFeatureBounds (atomOwner ⟨1554,by decide⟩) (atomSpan ⟨1554,by decide⟩) (atomLeft ⟨1554,by decide⟩) (atomRight ⟨1554,by decide⟩) := by
  have hs : atomSpan ⟨1554,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1554,by decide⟩ = (⟨3469600619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1554,by decide⟩ = (⟨433713833,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1554_0_0j0
  · exact n1554_0_0j1
  · exact n1554_0_0j2
  · exact n1554_0_0j3
  · exact n1554_0_0j4
  · exact n1554_0_0j5
  · exact n1554_0_0j6
  · exact n1554_0_0j7
  · exact n1554_0_0j8
  · exact n1554_0_0j9
  · exact n1554_0_0j10
private theorem n1555_0_0j0 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t0
private theorem n1555_0_0j1 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t1
private theorem n1555_0_0j2 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t2
private theorem n1555_0_0j3 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t3
private theorem n1555_0_0j5 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t5
private theorem n1555_0_0j6 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1555_0_0v (fun _ => activeSpan122) n1555_0_0t6
private theorem n1555_0_0j7 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t7
private theorem n1555_0_0j8 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t8
private theorem n1555_0_0j9 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1555_0_0v (by simp) n1555_0_0t9
private theorem n1555_0_0j4 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1555_valid endpointValue1556_valid endpointPass1555_4
private theorem n1555_0_0j10 : SpanFeatureComponent (atomOwner ⟨1555,by decide⟩) 122 (⟨433713833,707788800,by decide,by decide⟩ : ℚ) (⟨5140475,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1555_valid endpointValue1556_valid endpointPass1555_10
theorem atomReplay1555 : Numerics.SpanFeatureBounds (atomOwner ⟨1555,by decide⟩) (atomSpan ⟨1555,by decide⟩) (atomLeft ⟨1555,by decide⟩) (atomRight ⟨1555,by decide⟩) := by
  have hs : atomSpan ⟨1555,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1555,by decide⟩ = (⟨433713833,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1555,by decide⟩ = (⟨5140475,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1555_0_0j0
  · exact n1555_0_0j1
  · exact n1555_0_0j2
  · exact n1555_0_0j3
  · exact n1555_0_0j4
  · exact n1555_0_0j5
  · exact n1555_0_0j6
  · exact n1555_0_0j7
  · exact n1555_0_0j8
  · exact n1555_0_0j9
  · exact n1555_0_0j10
private theorem n1556_0_0j0 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t0
private theorem n1556_0_0j1 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t1
private theorem n1556_0_0j2 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t2
private theorem n1556_0_0j3 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t3
private theorem n1556_0_0j5 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t5
private theorem n1556_0_0j6 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1556_0_0v (fun _ => activeSpan122) n1556_0_0t6
private theorem n1556_0_0j7 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t7
private theorem n1556_0_0j8 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t8
private theorem n1556_0_0j9 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1556_0_0v (by simp) n1556_0_0t9
private theorem n1556_0_0j4 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1556_valid endpointValue1557_valid endpointPass1556_4
private theorem n1556_0_0j10 : SpanFeatureComponent (atomOwner ⟨1556,by decide⟩) 122 (⟨5140475,8388608,by decide,by decide⟩ : ℚ) (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1556_valid endpointValue1557_valid endpointPass1556_10
theorem atomReplay1556 : Numerics.SpanFeatureBounds (atomOwner ⟨1556,by decide⟩) (atomSpan ⟨1556,by decide⟩) (atomLeft ⟨1556,by decide⟩) (atomRight ⟨1556,by decide⟩) := by
  have hs : atomSpan ⟨1556,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1556,by decide⟩ = (⟨5140475,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1556,by decide⟩ = (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1556_0_0j0
  · exact n1556_0_0j1
  · exact n1556_0_0j2
  · exact n1556_0_0j3
  · exact n1556_0_0j4
  · exact n1556_0_0j5
  · exact n1556_0_0j6
  · exact n1556_0_0j7
  · exact n1556_0_0j8
  · exact n1556_0_0j9
  · exact n1556_0_0j10
private theorem n1557_0_0j0 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t0
private theorem n1557_0_0j1 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t1
private theorem n1557_0_0j2 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t2
private theorem n1557_0_0j3 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t3
private theorem n1557_0_0j5 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t5
private theorem n1557_0_0j6 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1557_0_0v (fun _ => activeSpan122) n1557_0_0t6
private theorem n1557_0_0j7 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t7
private theorem n1557_0_0j8 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t8
private theorem n1557_0_0j9 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1557_0_0v (by simp) n1557_0_0t9
private theorem n1557_0_0j4 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1557_valid endpointValue1558_valid endpointPass1557_4
private theorem n1557_0_0j10 : SpanFeatureComponent (atomOwner ⟨1557,by decide⟩) 122 (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) (⟨847151,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1557_valid endpointValue1558_valid endpointPass1557_10
theorem atomReplay1557 : Numerics.SpanFeatureBounds (atomOwner ⟨1557,by decide⟩) (atomSpan ⟨1557,by decide⟩) (atomLeft ⟨1557,by decide⟩) (atomRight ⟨1557,by decide⟩) := by
  have hs : atomSpan ⟨1557,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1557,by decide⟩ = (⟨27759004577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1557,by decide⟩ = (⟨847151,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1557_0_0j0
  · exact n1557_0_0j1
  · exact n1557_0_0j2
  · exact n1557_0_0j3
  · exact n1557_0_0j4
  · exact n1557_0_0j5
  · exact n1557_0_0j6
  · exact n1557_0_0j7
  · exact n1557_0_0j8
  · exact n1557_0_0j9
  · exact n1557_0_0j10
private theorem n1558_0_0j0 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t0
private theorem n1558_0_0j1 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t1
private theorem n1558_0_0j2 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t2
private theorem n1558_0_0j3 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t3
private theorem n1558_0_0j5 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t5
private theorem n1558_0_0j6 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1558_0_0v (fun _ => activeSpan122) n1558_0_0t6
private theorem n1558_0_0j7 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t7
private theorem n1558_0_0j8 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t8
private theorem n1558_0_0j9 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1558_0_0v (by simp) n1558_0_0t9
private theorem n1558_0_0j4 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1558_valid endpointValue1559_valid endpointPass1558_4
private theorem n1558_0_0j10 : SpanFeatureComponent (atomOwner ⟨1558,by decide⟩) 122 (⟨847151,1382400,by decide,by decide⟩ : ℚ) (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1558_valid endpointValue1559_valid endpointPass1558_10
theorem atomReplay1558 : Numerics.SpanFeatureBounds (atomOwner ⟨1558,by decide⟩) (atomSpan ⟨1558,by decide⟩) (atomLeft ⟨1558,by decide⟩) (atomRight ⟨1558,by decide⟩) := by
  have hs : atomSpan ⟨1558,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1558,by decide⟩ = (⟨847151,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1558,by decide⟩ = (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1558_0_0j0
  · exact n1558_0_0j1
  · exact n1558_0_0j2
  · exact n1558_0_0j3
  · exact n1558_0_0j4
  · exact n1558_0_0j5
  · exact n1558_0_0j6
  · exact n1558_0_0j7
  · exact n1558_0_0j8
  · exact n1558_0_0j9
  · exact n1558_0_0j10
private theorem n1559_0_0j0 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t0
private theorem n1559_0_0j1 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t1
private theorem n1559_0_0j2 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t2
private theorem n1559_0_0j3 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t3
private theorem n1559_0_0j5 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t5
private theorem n1559_0_0j6 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1559_0_0v (fun _ => activeSpan122) n1559_0_0t6
private theorem n1559_0_0j7 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t7
private theorem n1559_0_0j8 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t8
private theorem n1559_0_0j9 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1559_0_0v (by simp) n1559_0_0t9
private theorem n1559_0_0j4 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1559_valid endpointValue1560_valid endpointPass1559_4
private theorem n1559_0_0j10 : SpanFeatureComponent (atomOwner ⟨1559,by decide⟩) 122 (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1559_valid endpointValue1560_valid endpointPass1559_10
theorem atomReplay1559 : Numerics.SpanFeatureBounds (atomOwner ⟨1559,by decide⟩) (atomSpan ⟨1559,by decide⟩) (atomLeft ⟨1559,by decide⟩) (atomRight ⟨1559,by decide⟩) := by
  have hs : atomSpan ⟨1559,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1559,by decide⟩ = (⟨1028143821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1559,by decide⟩ = (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1559_0_0j0
  · exact n1559_0_0j1
  · exact n1559_0_0j2
  · exact n1559_0_0j3
  · exact n1559_0_0j4
  · exact n1559_0_0j5
  · exact n1559_0_0j6
  · exact n1559_0_0j7
  · exact n1559_0_0j8
  · exact n1559_0_0j9
  · exact n1559_0_0j10
private theorem n1560_0_0j0 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t0
private theorem n1560_0_0j1 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t1
private theorem n1560_0_0j2 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t2
private theorem n1560_0_0j3 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t3
private theorem n1560_0_0j5 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t5
private theorem n1560_0_0j6 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1560_0_0v (fun _ => activeSpan122) n1560_0_0t6
private theorem n1560_0_0j7 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t7
private theorem n1560_0_0j8 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t8
private theorem n1560_0_0j9 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1560_0_0v (by simp) n1560_0_0t9
private theorem n1560_0_0j4 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1560_valid endpointValue1561_valid endpointPass1560_4
private theorem n1560_0_0j10 : SpanFeatureComponent (atomOwner ⟨1560,by decide⟩) 122 (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1560_valid endpointValue1561_valid endpointPass1560_10
theorem atomReplay1560 : Numerics.SpanFeatureBounds (atomOwner ⟨1560,by decide⟩) (atomSpan ⟨1560,by decide⟩) (atomLeft ⟨1560,by decide⟩) (atomRight ⟨1560,by decide⟩) := by
  have hs : atomSpan ⟨1560,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1560,by decide⟩ = (⟨3470040271,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1560,by decide⟩ = (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1560_0_0j0
  · exact n1560_0_0j1
  · exact n1560_0_0j2
  · exact n1560_0_0j3
  · exact n1560_0_0j4
  · exact n1560_0_0j5
  · exact n1560_0_0j6
  · exact n1560_0_0j7
  · exact n1560_0_0j8
  · exact n1560_0_0j9
  · exact n1560_0_0j10
private theorem n1561_0_0j0 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t0
private theorem n1561_0_0j1 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t1
private theorem n1561_0_0j2 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t2
private theorem n1561_0_0j3 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t3
private theorem n1561_0_0j5 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t5
private theorem n1561_0_0j6 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1561_0_0v (fun _ => activeSpan122) n1561_0_0t6
private theorem n1561_0_0j7 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t7
private theorem n1561_0_0j8 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t8
private theorem n1561_0_0j9 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1561_0_0v (by simp) n1561_0_0t9
private theorem n1561_0_0j4 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1561_valid endpointValue1562_valid endpointPass1561_4
private theorem n1561_0_0j10 : SpanFeatureComponent (atomOwner ⟨1561,by decide⟩) 122 (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) (⟨16065509,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1561_valid endpointValue1562_valid endpointPass1561_10
theorem atomReplay1561 : Numerics.SpanFeatureBounds (atomOwner ⟨1561,by decide⟩) (atomSpan ⟨1561,by decide⟩) (atomLeft ⟨1561,by decide⟩) (atomRight ⟨1561,by decide⟩) := by
  have hs : atomSpan ⟨1561,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1561,by decide⟩ = (⟨5552152193,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1561,by decide⟩ = (⟨16065509,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1561_0_0j0
  · exact n1561_0_0j1
  · exact n1561_0_0j2
  · exact n1561_0_0j3
  · exact n1561_0_0j4
  · exact n1561_0_0j5
  · exact n1561_0_0j6
  · exact n1561_0_0j7
  · exact n1561_0_0j8
  · exact n1561_0_0j9
  · exact n1561_0_0j10
private theorem n1562_0_0j0 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t0
private theorem n1562_0_0j1 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t1
private theorem n1562_0_0j2 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t2
private theorem n1562_0_0j3 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t3
private theorem n1562_0_0j5 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t5
private theorem n1562_0_0j6 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1562_0_0v (fun _ => activeSpan122) n1562_0_0t6
private theorem n1562_0_0j7 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t7
private theorem n1562_0_0j8 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t8
private theorem n1562_0_0j9 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1562_0_0v (by simp) n1562_0_0t9
private theorem n1562_0_0j4 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1562_valid endpointValue1563_valid endpointPass1562_4
private theorem n1562_0_0j10 : SpanFeatureComponent (atomOwner ⟨1562,by decide⟩) 122 (⟨16065509,26214400,by decide,by decide⟩ : ℚ) (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1562_valid endpointValue1563_valid endpointPass1562_10
theorem atomReplay1562 : Numerics.SpanFeatureBounds (atomOwner ⟨1562,by decide⟩) (atomSpan ⟨1562,by decide⟩) (atomLeft ⟨1562,by decide⟩) (atomRight ⟨1562,by decide⟩) := by
  have hs : atomSpan ⟨1562,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1562,by decide⟩ = (⟨16065509,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1562,by decide⟩ = (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1562_0_0j0
  · exact n1562_0_0j1
  · exact n1562_0_0j2
  · exact n1562_0_0j3
  · exact n1562_0_0j4
  · exact n1562_0_0j5
  · exact n1562_0_0j6
  · exact n1562_0_0j7
  · exact n1562_0_0j8
  · exact n1562_0_0j9
  · exact n1562_0_0j10
private theorem n1563_0_0j0 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t0
private theorem n1563_0_0j1 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t1
private theorem n1563_0_0j2 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t2
private theorem n1563_0_0j3 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t3
private theorem n1563_0_0j5 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t5
private theorem n1563_0_0j6 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1563_0_0v (fun _ => activeSpan122) n1563_0_0t6
private theorem n1563_0_0j7 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t7
private theorem n1563_0_0j8 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t8
private theorem n1563_0_0j9 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1563_0_0v (by simp) n1563_0_0t9
private theorem n1563_0_0j4 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1563_valid endpointValue1564_valid endpointPass1563_4
private theorem n1563_0_0j10 : SpanFeatureComponent (atomOwner ⟨1563,by decide⟩) 122 (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1563_valid endpointValue1564_valid endpointPass1563_10
theorem atomReplay1563 : Numerics.SpanFeatureBounds (atomOwner ⟨1563,by decide⟩) (atomSpan ⟨1563,by decide⟩) (atomLeft ⟨1563,by decide⟩) (atomRight ⟨1563,by decide⟩) := by
  have hs : atomSpan ⟨1563,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1563,by decide⟩ = (⟨27761637923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1563,by decide⟩ = (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1563_0_0j0
  · exact n1563_0_0j1
  · exact n1563_0_0j2
  · exact n1563_0_0j3
  · exact n1563_0_0j4
  · exact n1563_0_0j5
  · exact n1563_0_0j6
  · exact n1563_0_0j7
  · exact n1563_0_0j8
  · exact n1563_0_0j9
  · exact n1563_0_0j10
private theorem n1564_0_0j0 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t0
private theorem n1564_0_0j1 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t1
private theorem n1564_0_0j2 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t2
private theorem n1564_0_0j3 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t3
private theorem n1564_0_0j5 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t5
private theorem n1564_0_0j6 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1564_0_0v (fun _ => activeSpan122) n1564_0_0t6
private theorem n1564_0_0j7 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t7
private theorem n1564_0_0j8 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t8
private theorem n1564_0_0j9 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1564_0_0v (by simp) n1564_0_0t9
private theorem n1564_0_0j4 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1564_valid endpointValue1565_valid endpointPass1564_4
private theorem n1564_0_0j10 : SpanFeatureComponent (atomOwner ⟨1564,by decide⟩) 122 (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1564_valid endpointValue1565_valid endpointPass1564_10
theorem atomReplay1564 : Numerics.SpanFeatureBounds (atomOwner ⟨1564,by decide⟩) (atomSpan ⟨1564,by decide⟩) (atomLeft ⟨1564,by decide⟩) (atomRight ⟨1564,by decide⟩) := by
  have hs : atomSpan ⟨1564,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1564,by decide⟩ = (⟨3470259509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1564,by decide⟩ = (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1564_0_0j0
  · exact n1564_0_0j1
  · exact n1564_0_0j2
  · exact n1564_0_0j3
  · exact n1564_0_0j4
  · exact n1564_0_0j5
  · exact n1564_0_0j6
  · exact n1564_0_0j7
  · exact n1564_0_0j8
  · exact n1564_0_0j9
  · exact n1564_0_0j10
private theorem n1565_0_0j0 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t0
private theorem n1565_0_0j1 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t1
private theorem n1565_0_0j2 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t2
private theorem n1565_0_0j3 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t3
private theorem n1565_0_0j5 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t5
private theorem n1565_0_0j6 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1565_0_0v (fun _ => activeSpan122) n1565_0_0t6
private theorem n1565_0_0j7 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t7
private theorem n1565_0_0j8 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t8
private theorem n1565_0_0j9 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1565_0_0v (by simp) n1565_0_0t9
private theorem n1565_0_0j4 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1565_valid endpointValue1566_valid endpointPass1565_4
private theorem n1565_0_0j10 : SpanFeatureComponent (atomOwner ⟨1565,by decide⟩) 122 (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) (⟨10844903,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1565_valid endpointValue1566_valid endpointPass1565_10
theorem atomReplay1565 : Numerics.SpanFeatureBounds (atomOwner ⟨1565,by decide⟩) (atomSpan ⟨1565,by decide⟩) (atomLeft ⟨1565,by decide⟩) (atomRight ⟨1565,by decide⟩) := by
  have hs : atomSpan ⟨1565,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1565,by decide⟩ = (⟨1028241259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1565,by decide⟩ = (⟨10844903,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1565_0_0j0
  · exact n1565_0_0j1
  · exact n1565_0_0j2
  · exact n1565_0_0j3
  · exact n1565_0_0j4
  · exact n1565_0_0j5
  · exact n1565_0_0j6
  · exact n1565_0_0j7
  · exact n1565_0_0j8
  · exact n1565_0_0j9
  · exact n1565_0_0j10
private theorem n1566_0_0j0 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t0
private theorem n1566_0_0j1 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t1
private theorem n1566_0_0j2 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t2
private theorem n1566_0_0j3 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t3
private theorem n1566_0_0j5 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t5
private theorem n1566_0_0j6 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1566_0_0v (fun _ => activeSpan122) n1566_0_0t6
private theorem n1566_0_0j7 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t7
private theorem n1566_0_0j8 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t8
private theorem n1566_0_0j9 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1566_0_0v (by simp) n1566_0_0t9
private theorem n1566_0_0j4 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1566_valid endpointValue1567_valid endpointPass1566_4
private theorem n1566_0_0j10 : SpanFeatureComponent (atomOwner ⟨1566,by decide⟩) 122 (⟨10844903,17694720,by decide,by decide⟩ : ℚ) (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1566_valid endpointValue1567_valid endpointPass1566_10
theorem atomReplay1566 : Numerics.SpanFeatureBounds (atomOwner ⟨1566,by decide⟩) (atomSpan ⟨1566,by decide⟩) (atomLeft ⟨1566,by decide⟩) (atomRight ⟨1566,by decide⟩) := by
  have hs : atomSpan ⟨1566,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1566,by decide⟩ = (⟨10844903,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1566,by decide⟩ = (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1566_0_0j0
  · exact n1566_0_0j1
  · exact n1566_0_0j2
  · exact n1566_0_0j3
  · exact n1566_0_0j4
  · exact n1566_0_0j5
  · exact n1566_0_0j6
  · exact n1566_0_0j7
  · exact n1566_0_0j8
  · exact n1566_0_0j9
  · exact n1566_0_0j10
private theorem n1567_0_0j0 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t0
private theorem n1567_0_0j1 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t1
private theorem n1567_0_0j2 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t2
private theorem n1567_0_0j3 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t3
private theorem n1567_0_0j5 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t5
private theorem n1567_0_0j6 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1567_0_0v (fun _ => activeSpan122) n1567_0_0t6
private theorem n1567_0_0j7 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t7
private theorem n1567_0_0j8 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t8
private theorem n1567_0_0j9 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1567_0_0v (by simp) n1567_0_0t9
private theorem n1567_0_0j4 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1567_valid endpointValue1568_valid endpointPass1567_4
private theorem n1567_0_0j10 : SpanFeatureComponent (atomOwner ⟨1567,by decide⟩) 122 (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) (⟨128536233,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1567_valid endpointValue1568_valid endpointPass1567_10
theorem atomReplay1567 : Numerics.SpanFeatureBounds (atomOwner ⟨1567,by decide⟩) (atomSpan ⟨1567,by decide⟩) (atomLeft ⟨1567,by decide⟩) (atomRight ⟨1567,by decide⟩) := by
  have hs : atomSpan ⟨1567,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1567,by decide⟩ = (⟨27763389127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1567,by decide⟩ = (⟨128536233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1567_0_0j0
  · exact n1567_0_0j1
  · exact n1567_0_0j2
  · exact n1567_0_0j3
  · exact n1567_0_0j4
  · exact n1567_0_0j5
  · exact n1567_0_0j6
  · exact n1567_0_0j7
  · exact n1567_0_0j8
  · exact n1567_0_0j9
  · exact n1567_0_0j10

theorem replayPart48 : CoversIndices AtomReplayed 1536 1568 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1536 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1536
  · intro h
    exact atomReplay1537
  · intro h
    exact atomReplay1538
  · intro h
    exact atomReplay1539
  · intro h
    exact atomReplay1540
  · intro h
    exact atomReplay1541
  · intro h
    exact atomReplay1542
  · intro h
    exact atomReplay1543
  · intro h
    exact atomReplay1544
  · intro h
    exact atomReplay1545
  · intro h
    exact atomReplay1546
  · intro h
    exact atomReplay1547
  · intro h
    exact atomReplay1548
  · intro h
    exact atomReplay1549
  · intro h
    exact atomReplay1550
  · intro h
    exact atomReplay1551
  · intro h
    exact atomReplay1552
  · intro h
    exact atomReplay1553
  · intro h
    exact atomReplay1554
  · intro h
    exact atomReplay1555
  · intro h
    exact atomReplay1556
  · intro h
    exact atomReplay1557
  · intro h
    exact atomReplay1558
  · intro h
    exact atomReplay1559
  · intro h
    exact atomReplay1560
  · intro h
    exact atomReplay1561
  · intro h
    exact atomReplay1562
  · intro h
    exact atomReplay1563
  · intro h
    exact atomReplay1564
  · intro h
    exact atomReplay1565
  · intro h
    exact atomReplay1566
  · intro h
    exact atomReplay1567
end Frankl.CertificateFeature
