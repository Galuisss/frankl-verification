import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part173
import Frankl.CertificateFeatureReplay.Part171
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5536_0_0j0 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t0
private theorem n5536_0_0j1 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t1
private theorem n5536_0_0j2 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t2
private theorem n5536_0_0j3 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t3
private theorem n5536_0_0j5 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t5
private theorem n5536_0_0j6 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5536_0_0v (fun _ => activeSpan129) n5536_0_0t6
private theorem n5536_0_0j7 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t7
private theorem n5536_0_0j8 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t8
private theorem n5536_0_0j9 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5536_0_0v (by simp) n5536_0_0t9
private theorem n5536_0_0j4 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5536_valid endpointValue5537_valid endpointPass5536_4
private theorem n5536_0_0j10 : SpanFeatureComponent (atomOwner ⟨5536,by decide⟩) 129 (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) (⟨456688151,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5536_valid endpointValue5537_valid endpointPass5536_10
theorem atomReplay5536 : Numerics.SpanFeatureBounds (atomOwner ⟨5536,by decide⟩) (atomSpan ⟨5536,by decide⟩) (atomLeft ⟨5536,by decide⟩) (atomRight ⟨5536,by decide⟩) := by
  have hs : atomSpan ⟨5536,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5536,by decide⟩ = (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5536,by decide⟩ = (⟨456688151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5536_0_0j0
  · exact n5536_0_0j1
  · exact n5536_0_0j2
  · exact n5536_0_0j3
  · exact n5536_0_0j4
  · exact n5536_0_0j5
  · exact n5536_0_0j6
  · exact n5536_0_0j7
  · exact n5536_0_0j8
  · exact n5536_0_0j9
  · exact n5536_0_0j10
private theorem n5537_0_0j0 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t0
private theorem n5537_0_0j1 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t1
private theorem n5537_0_0j2 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t2
private theorem n5537_0_0j3 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t3
private theorem n5537_0_0j5 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t5
private theorem n5537_0_0j6 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5537_0_0v (fun _ => activeSpan129) n5537_0_0t6
private theorem n5537_0_0j7 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t7
private theorem n5537_0_0j8 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t8
private theorem n5537_0_0j9 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5537_0_0v (by simp) n5537_0_0t9
private theorem n5537_0_0j4 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5537_valid endpointValue5538_valid endpointPass5537_4
private theorem n5537_0_0j10 : SpanFeatureComponent (atomOwner ⟨5537,by decide⟩) 129 (⟨456688151,707788800,by decide,by decide⟩ : ℚ) (⟨135316879,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5537_valid endpointValue5538_valid endpointPass5537_10
theorem atomReplay5537 : Numerics.SpanFeatureBounds (atomOwner ⟨5537,by decide⟩) (atomSpan ⟨5537,by decide⟩) (atomLeft ⟨5537,by decide⟩) (atomRight ⟨5537,by decide⟩) := by
  have hs : atomSpan ⟨5537,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5537,by decide⟩ = (⟨456688151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5537,by decide⟩ = (⟨135316879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5537_0_0j0
  · exact n5537_0_0j1
  · exact n5537_0_0j2
  · exact n5537_0_0j3
  · exact n5537_0_0j4
  · exact n5537_0_0j5
  · exact n5537_0_0j6
  · exact n5537_0_0j7
  · exact n5537_0_0j8
  · exact n5537_0_0j9
  · exact n5537_0_0j10
private theorem n5538_0_0j0 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t0
private theorem n5538_0_0j1 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t1
private theorem n5538_0_0j2 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t2
private theorem n5538_0_0j3 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t3
private theorem n5538_0_0j5 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t5
private theorem n5538_0_0j6 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5538_0_0v (fun _ => activeSpan129) n5538_0_0t6
private theorem n5538_0_0j7 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t7
private theorem n5538_0_0j8 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t8
private theorem n5538_0_0j9 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5538_0_0v (by simp) n5538_0_0t9
private theorem n5538_0_0j4 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5538_valid endpointValue5539_valid endpointPass5538_4
private theorem n5538_0_0j10 : SpanFeatureComponent (atomOwner ⟨5538,by decide⟩) 129 (⟨135316879,209715200,by decide,by decide⟩ : ℚ) (⟨57087611,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5538_valid endpointValue5539_valid endpointPass5538_10
theorem atomReplay5538 : Numerics.SpanFeatureBounds (atomOwner ⟨5538,by decide⟩) (atomSpan ⟨5538,by decide⟩) (atomLeft ⟨5538,by decide⟩) (atomRight ⟨5538,by decide⟩) := by
  have hs : atomSpan ⟨5538,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5538,by decide⟩ = (⟨135316879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5538,by decide⟩ = (⟨57087611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5538_0_0j0
  · exact n5538_0_0j1
  · exact n5538_0_0j2
  · exact n5538_0_0j3
  · exact n5538_0_0j4
  · exact n5538_0_0j5
  · exact n5538_0_0j6
  · exact n5538_0_0j7
  · exact n5538_0_0j8
  · exact n5538_0_0j9
  · exact n5538_0_0j10
private theorem n5539_0_0j0 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t0
private theorem n5539_0_0j1 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t1
private theorem n5539_0_0j2 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t2
private theorem n5539_0_0j3 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t3
private theorem n5539_0_0j5 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t5
private theorem n5539_0_0j6 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5539_0_0v (fun _ => activeSpan129) n5539_0_0t6
private theorem n5539_0_0j7 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t7
private theorem n5539_0_0j8 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t8
private theorem n5539_0_0j9 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5539_0_0v (by simp) n5539_0_0t9
private theorem n5539_0_0j4 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5539_valid endpointValue5540_valid endpointPass5539_4
private theorem n5539_0_0j10 : SpanFeatureComponent (atomOwner ⟨5539,by decide⟩) 129 (⟨57087611,88473600,by decide,by decide⟩ : ℚ) (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5539_valid endpointValue5540_valid endpointPass5539_10
theorem atomReplay5539 : Numerics.SpanFeatureBounds (atomOwner ⟨5539,by decide⟩) (atomSpan ⟨5539,by decide⟩) (atomLeft ⟨5539,by decide⟩) (atomRight ⟨5539,by decide⟩) := by
  have hs : atomSpan ⟨5539,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5539,by decide⟩ = (⟨57087611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5539,by decide⟩ = (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5539_0_0j0
  · exact n5539_0_0j1
  · exact n5539_0_0j2
  · exact n5539_0_0j3
  · exact n5539_0_0j4
  · exact n5539_0_0j5
  · exact n5539_0_0j6
  · exact n5539_0_0j7
  · exact n5539_0_0j8
  · exact n5539_0_0j9
  · exact n5539_0_0j10
private theorem n5540_0_0j0 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t0
private theorem n5540_0_0j1 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t1
private theorem n5540_0_0j2 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t2
private theorem n5540_0_0j3 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t3
private theorem n5540_0_0j5 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t5
private theorem n5540_0_0j6 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5540_0_0v (fun _ => activeSpan129) n5540_0_0t6
private theorem n5540_0_0j7 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t7
private theorem n5540_0_0j8 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t8
private theorem n5540_0_0j9 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5540_0_0v (by simp) n5540_0_0t9
private theorem n5540_0_0j4 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5540_valid endpointValue5541_valid endpointPass5540_4
private theorem n5540_0_0j10 : SpanFeatureComponent (atomOwner ⟨5540,by decide⟩) 129 (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) (⟨3383067,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5540_valid endpointValue5541_valid endpointPass5540_10
theorem atomReplay5540 : Numerics.SpanFeatureBounds (atomOwner ⟨5540,by decide⟩) (atomSpan ⟨5540,by decide⟩) (atomLeft ⟨5540,by decide⟩) (atomRight ⟨5540,by decide⟩) := by
  have hs : atomSpan ⟨5540,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5540,by decide⟩ = (⟨730731863,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5540,by decide⟩ = (⟨3383067,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5540_0_0j0
  · exact n5540_0_0j1
  · exact n5540_0_0j2
  · exact n5540_0_0j3
  · exact n5540_0_0j4
  · exact n5540_0_0j5
  · exact n5540_0_0j6
  · exact n5540_0_0j7
  · exact n5540_0_0j8
  · exact n5540_0_0j9
  · exact n5540_0_0j10
private theorem n5541_0_0j0 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t0
private theorem n5541_0_0j1 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t1
private theorem n5541_0_0j2 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t2
private theorem n5541_0_0j3 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t3
private theorem n5541_0_0j5 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t5
private theorem n5541_0_0j6 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5541_0_0v (fun _ => activeSpan129) n5541_0_0t6
private theorem n5541_0_0j7 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t7
private theorem n5541_0_0j8 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t8
private theorem n5541_0_0j9 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5541_0_0v (by simp) n5541_0_0t9
private theorem n5541_0_0j4 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5541_valid endpointValue5542_valid endpointPass5541_4
private theorem n5541_0_0j10 : SpanFeatureComponent (atomOwner ⟨5541,by decide⟩) 129 (⟨3383067,5242880,by decide,by decide⟩ : ℚ) (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5541_valid endpointValue5542_valid endpointPass5541_10
theorem atomReplay5541 : Numerics.SpanFeatureBounds (atomOwner ⟨5541,by decide⟩) (atomSpan ⟨5541,by decide⟩) (atomLeft ⟨5541,by decide⟩) (atomRight ⟨5541,by decide⟩) := by
  have hs : atomSpan ⟨5541,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5541,by decide⟩ = (⟨3383067,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5541,by decide⟩ = (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5541_0_0j0
  · exact n5541_0_0j1
  · exact n5541_0_0j2
  · exact n5541_0_0j3
  · exact n5541_0_0j4
  · exact n5541_0_0j5
  · exact n5541_0_0j6
  · exact n5541_0_0j7
  · exact n5541_0_0j8
  · exact n5541_0_0j9
  · exact n5541_0_0j10
private theorem n5542_0_0j0 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t0
private theorem n5542_0_0j1 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t1
private theorem n5542_0_0j2 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t2
private theorem n5542_0_0j3 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t3
private theorem n5542_0_0j5 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t5
private theorem n5542_0_0j6 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5542_0_0v (fun _ => activeSpan129) n5542_0_0t6
private theorem n5542_0_0j7 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t7
private theorem n5542_0_0j8 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t8
private theorem n5542_0_0j9 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5542_0_0v (by simp) n5542_0_0t9
private theorem n5542_0_0j4 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5542_valid endpointValue5543_valid endpointPass5542_4
private theorem n5542_0_0j10 : SpanFeatureComponent (atomOwner ⟨5542,by decide⟩) 129 (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) (⟨7136369,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5542_valid endpointValue5543_valid endpointPass5542_10
theorem atomReplay5542 : Numerics.SpanFeatureBounds (atomOwner ⟨5542,by decide⟩) (atomSpan ⟨5542,by decide⟩) (atomLeft ⟨5542,by decide⟩) (atomRight ⟨5542,by decide⟩) := by
  have hs : atomSpan ⟨5542,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5542,by decide⟩ = (⟨3653766233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5542,by decide⟩ = (⟨7136369,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5542_0_0j0
  · exact n5542_0_0j1
  · exact n5542_0_0j2
  · exact n5542_0_0j3
  · exact n5542_0_0j4
  · exact n5542_0_0j5
  · exact n5542_0_0j6
  · exact n5542_0_0j7
  · exact n5542_0_0j8
  · exact n5542_0_0j9
  · exact n5542_0_0j10
private theorem n5543_0_0j0 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t0
private theorem n5543_0_0j1 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t1
private theorem n5543_0_0j2 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t2
private theorem n5543_0_0j3 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t3
private theorem n5543_0_0j5 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t5
private theorem n5543_0_0j6 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5543_0_0v (fun _ => activeSpan129) n5543_0_0t6
private theorem n5543_0_0j7 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t7
private theorem n5543_0_0j8 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t8
private theorem n5543_0_0j9 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5543_0_0v (by simp) n5543_0_0t9
private theorem n5543_0_0j4 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5543_valid endpointValue5544_valid endpointPass5543_4
private theorem n5543_0_0j10 : SpanFeatureComponent (atomOwner ⟨5543,by decide⟩) 129 (⟨7136369,11059200,by decide,by decide⟩ : ℚ) (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5543_valid endpointValue5544_valid endpointPass5543_10
theorem atomReplay5543 : Numerics.SpanFeatureBounds (atomOwner ⟨5543,by decide⟩) (atomSpan ⟨5543,by decide⟩) (atomLeft ⟨5543,by decide⟩) (atomRight ⟨5543,by decide⟩) := by
  have hs : atomSpan ⟨5543,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5543,by decide⟩ = (⟨7136369,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5543,by decide⟩ = (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5543_0_0j0
  · exact n5543_0_0j1
  · exact n5543_0_0j2
  · exact n5543_0_0j3
  · exact n5543_0_0j4
  · exact n5543_0_0j5
  · exact n5543_0_0j6
  · exact n5543_0_0j7
  · exact n5543_0_0j8
  · exact n5543_0_0j9
  · exact n5543_0_0j10
private theorem n5544_0_0j0 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t0
private theorem n5544_0_0j1 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t1
private theorem n5544_0_0j2 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t2
private theorem n5544_0_0j3 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t3
private theorem n5544_0_0j5 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t5
private theorem n5544_0_0j6 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5544_0_0v (fun _ => activeSpan129) n5544_0_0t6
private theorem n5544_0_0j7 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t7
private theorem n5544_0_0j8 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t8
private theorem n5544_0_0j9 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5544_0_0v (by simp) n5544_0_0t9
private theorem n5544_0_0j4 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5544_valid endpointValue5545_valid endpointPass5544_4
private theorem n5544_0_0j10 : SpanFeatureComponent (atomOwner ⟨5544,by decide⟩) 129 (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) (⟨135328757,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5544_valid endpointValue5545_valid endpointPass5544_10
theorem atomReplay5544 : Numerics.SpanFeatureBounds (atomOwner ⟨5544,by decide⟩) (atomSpan ⟨5544,by decide⟩) (atomLeft ⟨5544,by decide⟩) (atomRight ⟨5544,by decide⟩) := by
  have hs : atomSpan ⟨5544,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5544,by decide⟩ = (⟨5846157731,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5544,by decide⟩ = (⟨135328757,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5544_0_0j0
  · exact n5544_0_0j1
  · exact n5544_0_0j2
  · exact n5544_0_0j3
  · exact n5544_0_0j4
  · exact n5544_0_0j5
  · exact n5544_0_0j6
  · exact n5544_0_0j7
  · exact n5544_0_0j8
  · exact n5544_0_0j9
  · exact n5544_0_0j10
private theorem n5545_0_0j0 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t0
private theorem n5545_0_0j1 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t1
private theorem n5545_0_0j2 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t2
private theorem n5545_0_0j3 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t3
private theorem n5545_0_0j5 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t5
private theorem n5545_0_0j6 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5545_0_0v (fun _ => activeSpan129) n5545_0_0t6
private theorem n5545_0_0j7 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t7
private theorem n5545_0_0j8 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t8
private theorem n5545_0_0j9 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5545_0_0v (by simp) n5545_0_0t9
private theorem n5545_0_0j4 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5545_valid endpointValue5546_valid endpointPass5545_4
private theorem n5545_0_0j10 : SpanFeatureComponent (atomOwner ⟨5545,by decide⟩) 129 (⟨135328757,209715200,by decide,by decide⟩ : ℚ) (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5545_valid endpointValue5546_valid endpointPass5545_10
theorem atomReplay5545 : Numerics.SpanFeatureBounds (atomOwner ⟨5545,by decide⟩) (atomSpan ⟨5545,by decide⟩) (atomLeft ⟨5545,by decide⟩) (atomRight ⟨5545,by decide⟩) := by
  have hs : atomSpan ⟨5545,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5545,by decide⟩ = (⟨135328757,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5545,by decide⟩ = (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5545_0_0j0
  · exact n5545_0_0j1
  · exact n5545_0_0j2
  · exact n5545_0_0j3
  · exact n5545_0_0j4
  · exact n5545_0_0j5
  · exact n5545_0_0j6
  · exact n5545_0_0j7
  · exact n5545_0_0j8
  · exact n5545_0_0j9
  · exact n5545_0_0j10
private theorem n5546_0_0j0 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t0
private theorem n5546_0_0j1 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t1
private theorem n5546_0_0j2 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t2
private theorem n5546_0_0j3 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t3
private theorem n5546_0_0j5 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t5
private theorem n5546_0_0j6 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5546_0_0v (fun _ => activeSpan129) n5546_0_0t6
private theorem n5546_0_0j7 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t7
private theorem n5546_0_0j8 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t8
private theorem n5546_0_0j9 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5546_0_0v (by simp) n5546_0_0t9
private theorem n5546_0_0j4 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5546_valid endpointValue5547_valid endpointPass5546_4
private theorem n5546_0_0j10 : SpanFeatureComponent (atomOwner ⟨5546,by decide⟩) 129 (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) (⟨91348319,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5546_valid endpointValue5547_valid endpointPass5546_10
theorem atomReplay5546 : Numerics.SpanFeatureBounds (atomOwner ⟨5546,by decide⟩) (atomSpan ⟨5546,by decide⟩) (atomLeft ⟨5546,by decide⟩) (atomRight ⟨5546,by decide⟩) := by
  have hs : atomSpan ⟨5546,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5546,by decide⟩ = (⟨29231235989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5546,by decide⟩ = (⟨91348319,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5546_0_0j0
  · exact n5546_0_0j1
  · exact n5546_0_0j2
  · exact n5546_0_0j3
  · exact n5546_0_0j4
  · exact n5546_0_0j5
  · exact n5546_0_0j6
  · exact n5546_0_0j7
  · exact n5546_0_0j8
  · exact n5546_0_0j9
  · exact n5546_0_0j10
private theorem n5547_0_0j0 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t0
private theorem n5547_0_0j1 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t1
private theorem n5547_0_0j2 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t2
private theorem n5547_0_0j3 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t3
private theorem n5547_0_0j5 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t5
private theorem n5547_0_0j6 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5547_0_0v (fun _ => activeSpan129) n5547_0_0t6
private theorem n5547_0_0j7 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t7
private theorem n5547_0_0j8 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t8
private theorem n5547_0_0j9 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5547_0_0v (by simp) n5547_0_0t9
private theorem n5547_0_0j4 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5547_valid endpointValue5548_valid endpointPass5547_4
private theorem n5547_0_0j10 : SpanFeatureComponent (atomOwner ⟨5547,by decide⟩) 129 (⟨91348319,141557760,by decide,by decide⟩ : ℚ) (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5547_valid endpointValue5548_valid endpointPass5547_10
theorem atomReplay5547 : Numerics.SpanFeatureBounds (atomOwner ⟨5547,by decide⟩) (atomSpan ⟨5547,by decide⟩) (atomLeft ⟨5547,by decide⟩) (atomRight ⟨5547,by decide⟩) := by
  have hs : atomSpan ⟨5547,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5547,by decide⟩ = (⟨91348319,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5547,by decide⟩ = (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5547_0_0j0
  · exact n5547_0_0j1
  · exact n5547_0_0j2
  · exact n5547_0_0j3
  · exact n5547_0_0j4
  · exact n5547_0_0j5
  · exact n5547_0_0j6
  · exact n5547_0_0j7
  · exact n5547_0_0j8
  · exact n5547_0_0j9
  · exact n5547_0_0j10
private theorem n5548_0_0j0 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t0
private theorem n5548_0_0j1 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t1
private theorem n5548_0_0j2 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t2
private theorem n5548_0_0j3 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t3
private theorem n5548_0_0j5 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t5
private theorem n5548_0_0j6 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5548_0_0v (fun _ => activeSpan129) n5548_0_0t6
private theorem n5548_0_0j7 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t7
private theorem n5548_0_0j8 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t8
private theorem n5548_0_0j9 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5548_0_0v (by simp) n5548_0_0t9
private theorem n5548_0_0j4 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5548_valid endpointValue5549_valid endpointPass5548_4
private theorem n5548_0_0j10 : SpanFeatureComponent (atomOwner ⟨5548,by decide⟩) 129 (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5548_valid endpointValue5549_valid endpointPass5548_10
theorem atomReplay5548 : Numerics.SpanFeatureBounds (atomOwner ⟨5548,by decide⟩) (atomSpan ⟨5548,by decide⟩) (atomLeft ⟨5548,by decide⟩) (atomRight ⟨5548,by decide⟩) := by
  have hs : atomSpan ⟨5548,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5548,by decide⟩ = (⟨1082655177,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5548,by decide⟩ = (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5548_0_0j0
  · exact n5548_0_0j1
  · exact n5548_0_0j2
  · exact n5548_0_0j3
  · exact n5548_0_0j4
  · exact n5548_0_0j5
  · exact n5548_0_0j6
  · exact n5548_0_0j7
  · exact n5548_0_0j8
  · exact n5548_0_0j9
  · exact n5548_0_0j10
private theorem n5549_0_0j0 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t0
private theorem n5549_0_0j1 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t1
private theorem n5549_0_0j2 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t2
private theorem n5549_0_0j3 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t3
private theorem n5549_0_0j5 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t5
private theorem n5549_0_0j6 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5549_0_0v (fun _ => activeSpan129) n5549_0_0t6
private theorem n5549_0_0j7 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t7
private theorem n5549_0_0j8 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t8
private theorem n5549_0_0j9 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5549_0_0v (by simp) n5549_0_0t9
private theorem n5549_0_0j4 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5549_valid endpointValue5550_valid endpointPass5549_4
private theorem n5549_0_0j10 : SpanFeatureComponent (atomOwner ⟨5549,by decide⟩) 129 (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5549_valid endpointValue5550_valid endpointPass5549_10
theorem atomReplay5549 : Numerics.SpanFeatureBounds (atomOwner ⟨5549,by decide⟩) (atomSpan ⟨5549,by decide⟩) (atomLeft ⟨5549,by decide⟩) (atomRight ⟨5549,by decide⟩) := by
  have hs : atomSpan ⟨5549,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5549,by decide⟩ = (⟨730797977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5549,by decide⟩ = (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5549_0_0j0
  · exact n5549_0_0j1
  · exact n5549_0_0j2
  · exact n5549_0_0j3
  · exact n5549_0_0j4
  · exact n5549_0_0j5
  · exact n5549_0_0j6
  · exact n5549_0_0j7
  · exact n5549_0_0j8
  · exact n5549_0_0j9
  · exact n5549_0_0j10
private theorem n5550_0_0j0 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t0
private theorem n5550_0_0j1 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t1
private theorem n5550_0_0j2 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t2
private theorem n5550_0_0j3 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t3
private theorem n5550_0_0j5 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t5
private theorem n5550_0_0j6 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5550_0_0v (fun _ => activeSpan129) n5550_0_0t6
private theorem n5550_0_0j7 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t7
private theorem n5550_0_0j8 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t8
private theorem n5550_0_0j9 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5550_0_0v (by simp) n5550_0_0t9
private theorem n5550_0_0j4 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5550_valid endpointValue5551_valid endpointPass5550_4
private theorem n5550_0_0j10 : SpanFeatureComponent (atomOwner ⟨5550,by decide⟩) 129 (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) (⟨2114611,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5550_valid endpointValue5551_valid endpointPass5550_10
theorem atomReplay5550 : Numerics.SpanFeatureBounds (atomOwner ⟨5550,by decide⟩) (atomSpan ⟨5550,by decide⟩) (atomLeft ⟨5550,by decide⟩) (atomRight ⟨5550,by decide⟩) := by
  have hs : atomSpan ⟨5550,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5550,by decide⟩ = (⟨29232149977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5550,by decide⟩ = (⟨2114611,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5550_0_0j0
  · exact n5550_0_0j1
  · exact n5550_0_0j2
  · exact n5550_0_0j3
  · exact n5550_0_0j4
  · exact n5550_0_0j5
  · exact n5550_0_0j6
  · exact n5550_0_0j7
  · exact n5550_0_0j8
  · exact n5550_0_0j9
  · exact n5550_0_0j10
private theorem n5551_0_0j0 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t0
private theorem n5551_0_0j1 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t1
private theorem n5551_0_0j2 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t2
private theorem n5551_0_0j3 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t3
private theorem n5551_0_0j5 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t5
private theorem n5551_0_0j6 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5551_0_0v (fun _ => activeSpan129) n5551_0_0t6
private theorem n5551_0_0j7 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t7
private theorem n5551_0_0j8 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t8
private theorem n5551_0_0j9 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5551_0_0v (by simp) n5551_0_0t9
private theorem n5551_0_0j4 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5551_valid endpointValue5552_valid endpointPass5551_4
private theorem n5551_0_0j10 : SpanFeatureComponent (atomOwner ⟨5551,by decide⟩) 129 (⟨2114611,3276800,by decide,by decide⟩ : ℚ) (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5551_valid endpointValue5552_valid endpointPass5551_10
theorem atomReplay5551 : Numerics.SpanFeatureBounds (atomOwner ⟨5551,by decide⟩) (atomSpan ⟨5551,by decide⟩) (atomLeft ⟨5551,by decide⟩) (atomRight ⟨5551,by decide⟩) := by
  have hs : atomSpan ⟨5551,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5551,by decide⟩ = (⟨2114611,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5551,by decide⟩ = (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5551_0_0j0
  · exact n5551_0_0j1
  · exact n5551_0_0j2
  · exact n5551_0_0j3
  · exact n5551_0_0j4
  · exact n5551_0_0j5
  · exact n5551_0_0j6
  · exact n5551_0_0j7
  · exact n5551_0_0j8
  · exact n5551_0_0j9
  · exact n5551_0_0j10
private theorem n5552_0_0j0 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t0
private theorem n5552_0_0j1 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t1
private theorem n5552_0_0j2 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t2
private theorem n5552_0_0j3 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t3
private theorem n5552_0_0j5 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t5
private theorem n5552_0_0j6 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5552_0_0v (fun _ => activeSpan129) n5552_0_0t6
private theorem n5552_0_0j7 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t7
private theorem n5552_0_0j8 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t8
private theorem n5552_0_0j9 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5552_0_0v (by simp) n5552_0_0t9
private theorem n5552_0_0j4 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5552_valid endpointValue5553_valid endpointPass5552_4
private theorem n5552_0_0j10 : SpanFeatureComponent (atomOwner ⟨5552,by decide⟩) 129 (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5552_valid endpointValue5553_valid endpointPass5552_10
theorem atomReplay5552 : Numerics.SpanFeatureBounds (atomOwner ⟨5552,by decide⟩) (atomSpan ⟨5552,by decide⟩) (atomLeft ⟨5552,by decide⟩) (atomRight ⟨5552,by decide⟩) := by
  have hs : atomSpan ⟨5552,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5552,by decide⟩ = (⟨5846523307,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5552,by decide⟩ = (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5552_0_0j0
  · exact n5552_0_0j1
  · exact n5552_0_0j2
  · exact n5552_0_0j3
  · exact n5552_0_0j4
  · exact n5552_0_0j5
  · exact n5552_0_0j6
  · exact n5552_0_0j7
  · exact n5552_0_0j8
  · exact n5552_0_0j9
  · exact n5552_0_0j10
private theorem n5553_0_0j0 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t0
private theorem n5553_0_0j1 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t1
private theorem n5553_0_0j2 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t2
private theorem n5553_0_0j3 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t3
private theorem n5553_0_0j5 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t5
private theorem n5553_0_0j6 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5553_0_0v (fun _ => activeSpan129) n5553_0_0t6
private theorem n5553_0_0j7 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t7
private theorem n5553_0_0j8 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t8
private theorem n5553_0_0j9 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5553_0_0v (by simp) n5553_0_0t9
private theorem n5553_0_0j4 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5553_valid endpointValue5554_valid endpointPass5553_4
private theorem n5553_0_0j10 : SpanFeatureComponent (atomOwner ⟨5553,by decide⟩) 129 (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) (⟨216541403,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5553_valid endpointValue5554_valid endpointPass5553_10
theorem atomReplay5553 : Numerics.SpanFeatureBounds (atomOwner ⟨5553,by decide⟩) (atomSpan ⟨5553,by decide⟩) (atomLeft ⟨5553,by decide⟩) (atomRight ⟨5553,by decide⟩) := by
  have hs : atomSpan ⟨5553,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5553,by decide⟩ = (⟨3654106523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5553,by decide⟩ = (⟨216541403,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5553_0_0j0
  · exact n5553_0_0j1
  · exact n5553_0_0j2
  · exact n5553_0_0j3
  · exact n5553_0_0j4
  · exact n5553_0_0j5
  · exact n5553_0_0j6
  · exact n5553_0_0j7
  · exact n5553_0_0j8
  · exact n5553_0_0j9
  · exact n5553_0_0j10
private theorem n5554_0_0j0 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t0
private theorem n5554_0_0j1 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t1
private theorem n5554_0_0j2 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t2
private theorem n5554_0_0j3 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t3
private theorem n5554_0_0j5 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t5
private theorem n5554_0_0j6 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5554_0_0v (fun _ => activeSpan129) n5554_0_0t6
private theorem n5554_0_0j7 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t7
private theorem n5554_0_0j8 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t8
private theorem n5554_0_0j9 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5554_0_0v (by simp) n5554_0_0t9
private theorem n5554_0_0j4 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5554_valid endpointValue5555_valid endpointPass5554_4
private theorem n5554_0_0j10 : SpanFeatureComponent (atomOwner ⟨5554,by decide⟩) 129 (⟨216541403,335544320,by decide,by decide⟩ : ℚ) (⟨456770753,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5554_valid endpointValue5555_valid endpointPass5554_10
theorem atomReplay5554 : Numerics.SpanFeatureBounds (atomOwner ⟨5554,by decide⟩) (atomSpan ⟨5554,by decide⟩) (atomLeft ⟨5554,by decide⟩) (atomRight ⟨5554,by decide⟩) := by
  have hs : atomSpan ⟨5554,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5554,by decide⟩ = (⟨216541403,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5554,by decide⟩ = (⟨456770753,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5554_0_0j0
  · exact n5554_0_0j1
  · exact n5554_0_0j2
  · exact n5554_0_0j3
  · exact n5554_0_0j4
  · exact n5554_0_0j5
  · exact n5554_0_0j6
  · exact n5554_0_0j7
  · exact n5554_0_0j8
  · exact n5554_0_0j9
  · exact n5554_0_0j10
private theorem n5555_0_0j0 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t0
private theorem n5555_0_0j1 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t1
private theorem n5555_0_0j2 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t2
private theorem n5555_0_0j3 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t3
private theorem n5555_0_0j5 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t5
private theorem n5555_0_0j6 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5555_0_0v (fun _ => activeSpan129) n5555_0_0t6
private theorem n5555_0_0j7 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t7
private theorem n5555_0_0j8 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t8
private theorem n5555_0_0j9 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5555_0_0v (by simp) n5555_0_0t9
private theorem n5555_0_0j4 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5555_valid endpointValue5556_valid endpointPass5555_4
private theorem n5555_0_0j10 : SpanFeatureComponent (atomOwner ⟨5555,by decide⟩) 129 (⟨456770753,707788800,by decide,by decide⟩ : ℚ) (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5555_valid endpointValue5556_valid endpointPass5555_10
theorem atomReplay5555 : Numerics.SpanFeatureBounds (atomOwner ⟨5555,by decide⟩) (atomSpan ⟨5555,by decide⟩) (atomLeft ⟨5555,by decide⟩) (atomRight ⟨5555,by decide⟩) := by
  have hs : atomSpan ⟨5555,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5555,by decide⟩ = (⟨456770753,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5555,by decide⟩ = (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5555_0_0j0
  · exact n5555_0_0j1
  · exact n5555_0_0j2
  · exact n5555_0_0j3
  · exact n5555_0_0j4
  · exact n5555_0_0j5
  · exact n5555_0_0j6
  · exact n5555_0_0j7
  · exact n5555_0_0j8
  · exact n5555_0_0j9
  · exact n5555_0_0j10
private theorem n5556_0_0j0 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t0
private theorem n5556_0_0j1 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t1
private theorem n5556_0_0j2 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t2
private theorem n5556_0_0j3 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t3
private theorem n5556_0_0j5 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t5
private theorem n5556_0_0j6 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5556_0_0v (fun _ => activeSpan129) n5556_0_0t6
private theorem n5556_0_0j7 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t7
private theorem n5556_0_0j8 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t8
private theorem n5556_0_0j9 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5556_0_0v (by simp) n5556_0_0t9
private theorem n5556_0_0j4 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5556_valid endpointValue5557_valid endpointPass5556_4
private theorem n5556_0_0j10 : SpanFeatureComponent (atomOwner ⟨5556,by decide⟩) 129 (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) (⟨27068343,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5556_valid endpointValue5557_valid endpointPass5556_10
theorem atomReplay5556 : Numerics.SpanFeatureBounds (atomOwner ⟨5556,by decide⟩) (atomSpan ⟨5556,by decide⟩) (atomLeft ⟨5556,by decide⟩) (atomRight ⟨5556,by decide⟩) := by
  have hs : atomSpan ⟨5556,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5556,by decide⟩ = (⟨29233568539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5556,by decide⟩ = (⟨27068343,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5556_0_0j0
  · exact n5556_0_0j1
  · exact n5556_0_0j2
  · exact n5556_0_0j3
  · exact n5556_0_0j4
  · exact n5556_0_0j5
  · exact n5556_0_0j6
  · exact n5556_0_0j7
  · exact n5556_0_0j8
  · exact n5556_0_0j9
  · exact n5556_0_0j10
private theorem n5557_0_0j0 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t0
private theorem n5557_0_0j1 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t1
private theorem n5557_0_0j2 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t2
private theorem n5557_0_0j3 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t3
private theorem n5557_0_0j5 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t5
private theorem n5557_0_0j6 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5557_0_0v (fun _ => activeSpan129) n5557_0_0t6
private theorem n5557_0_0j7 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t7
private theorem n5557_0_0j8 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t8
private theorem n5557_0_0j9 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5557_0_0v (by simp) n5557_0_0t9
private theorem n5557_0_0j4 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5557_valid endpointValue5558_valid endpointPass5557_4
private theorem n5557_0_0j10 : SpanFeatureComponent (atomOwner ⟨5557,by decide⟩) 129 (⟨27068343,41943040,by decide,by decide⟩ : ℚ) (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5557_valid endpointValue5558_valid endpointPass5557_10
theorem atomReplay5557 : Numerics.SpanFeatureBounds (atomOwner ⟨5557,by decide⟩) (atomSpan ⟨5557,by decide⟩) (atomLeft ⟨5557,by decide⟩) (atomRight ⟨5557,by decide⟩) := by
  have hs : atomSpan ⟨5557,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5557,by decide⟩ = (⟨27068343,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5557,by decide⟩ = (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5557_0_0j0
  · exact n5557_0_0j1
  · exact n5557_0_0j2
  · exact n5557_0_0j3
  · exact n5557_0_0j4
  · exact n5557_0_0j5
  · exact n5557_0_0j6
  · exact n5557_0_0j7
  · exact n5557_0_0j8
  · exact n5557_0_0j9
  · exact n5557_0_0j10
private theorem n5558_0_0j0 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t0
private theorem n5558_0_0j1 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t1
private theorem n5558_0_0j2 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t2
private theorem n5558_0_0j3 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t3
private theorem n5558_0_0j5 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t5
private theorem n5558_0_0j6 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5558_0_0v (fun _ => activeSpan129) n5558_0_0t6
private theorem n5558_0_0j7 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t7
private theorem n5558_0_0j8 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t8
private theorem n5558_0_0j9 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5558_0_0v (by simp) n5558_0_0t9
private theorem n5558_0_0j4 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5558_valid endpointValue5559_valid endpointPass5558_4
private theorem n5558_0_0j10 : SpanFeatureComponent (atomOwner ⟨5558,by decide⟩) 129 (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) (⟨697,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5558_valid endpointValue5559_valid endpointPass5558_10
theorem atomReplay5558 : Numerics.SpanFeatureBounds (atomOwner ⟨5558,by decide⟩) (atomSpan ⟨5558,by decide⟩) (atomLeft ⟨5558,by decide⟩) (atomRight ⟨5558,by decide⟩) := by
  have hs : atomSpan ⟨5558,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5558,by decide⟩ = (⟨29234053889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5558,by decide⟩ = (⟨697,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5558_0_0j0
  · exact n5558_0_0j1
  · exact n5558_0_0j2
  · exact n5558_0_0j3
  · exact n5558_0_0j4
  · exact n5558_0_0j5
  · exact n5558_0_0j6
  · exact n5558_0_0j7
  · exact n5558_0_0j8
  · exact n5558_0_0j9
  · exact n5558_0_0j10
private theorem n5559_0_0j0 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t0
private theorem n5559_0_0j1 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t1
private theorem n5559_0_0j2 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t2
private theorem n5559_0_0j3 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t3
private theorem n5559_0_0j5 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t5
private theorem n5559_0_0j6 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5559_0_0v (fun _ => activeSpan129) n5559_0_0t6
private theorem n5559_0_0j7 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t7
private theorem n5559_0_0j8 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t8
private theorem n5559_0_0j9 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5559_0_0v (by simp) n5559_0_0t9
private theorem n5559_0_0j4 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5559_valid endpointValue5560_valid endpointPass5559_4
private theorem n5559_0_0j10 : SpanFeatureComponent (atomOwner ⟨5559,by decide⟩) 129 (⟨697,1080,by decide,by decide⟩ : ℚ) (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5559_valid endpointValue5560_valid endpointPass5559_10
theorem atomReplay5559 : Numerics.SpanFeatureBounds (atomOwner ⟨5559,by decide⟩) (atomSpan ⟨5559,by decide⟩) (atomLeft ⟨5559,by decide⟩) (atomRight ⟨5559,by decide⟩) := by
  have hs : atomSpan ⟨5559,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5559,by decide⟩ = (⟨697,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5559,by decide⟩ = (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5559_0_0j0
  · exact n5559_0_0j1
  · exact n5559_0_0j2
  · exact n5559_0_0j3
  · exact n5559_0_0j4
  · exact n5559_0_0j5
  · exact n5559_0_0j6
  · exact n5559_0_0j7
  · exact n5559_0_0j8
  · exact n5559_0_0j9
  · exact n5559_0_0j10
private theorem n5560_0_0j0 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t0
private theorem n5560_0_0j1 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t1
private theorem n5560_0_0j2 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t2
private theorem n5560_0_0j3 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t3
private theorem n5560_0_0j5 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t5
private theorem n5560_0_0j6 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5560_0_0v (fun _ => activeSpan129) n5560_0_0t6
private theorem n5560_0_0j7 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t7
private theorem n5560_0_0j8 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t8
private theorem n5560_0_0j9 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5560_0_0v (by simp) n5560_0_0t9
private theorem n5560_0_0j4 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5560_valid endpointValue5561_valid endpointPass5560_4
private theorem n5560_0_0j10 : SpanFeatureComponent (atomOwner ⟨5560,by decide⟩) 129 (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5560_valid endpointValue5561_valid endpointPass5560_10
theorem atomReplay5560 : Numerics.SpanFeatureBounds (atomOwner ⟨5560,by decide⟩) (atomSpan ⟨5560,by decide⟩) (atomLeft ⟨5560,by decide⟩) (atomRight ⟨5560,by decide⟩) := by
  have hs : atomSpan ⟨5560,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5560,by decide⟩ = (⟨1082760941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5560,by decide⟩ = (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5560_0_0j0
  · exact n5560_0_0j1
  · exact n5560_0_0j2
  · exact n5560_0_0j3
  · exact n5560_0_0j4
  · exact n5560_0_0j5
  · exact n5560_0_0j6
  · exact n5560_0_0j7
  · exact n5560_0_0j8
  · exact n5560_0_0j9
  · exact n5560_0_0j10
private theorem n5561_0_0j0 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t0
private theorem n5561_0_0j1 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t1
private theorem n5561_0_0j2 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t2
private theorem n5561_0_0j3 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t3
private theorem n5561_0_0j5 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t5
private theorem n5561_0_0j6 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5561_0_0v (fun _ => activeSpan129) n5561_0_0t6
private theorem n5561_0_0j7 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t7
private theorem n5561_0_0j8 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t8
private theorem n5561_0_0j9 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5561_0_0v (by simp) n5561_0_0t9
private theorem n5561_0_0j4 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5561_valid endpointValue5562_valid endpointPass5561_4
private theorem n5561_0_0j10 : SpanFeatureComponent (atomOwner ⟨5561,by decide⟩) 129 (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5561_valid endpointValue5562_valid endpointPass5561_10
theorem atomReplay5561 : Numerics.SpanFeatureBounds (atomOwner ⟨5561,by decide⟩) (atomSpan ⟨5561,by decide⟩) (atomLeft ⟨5561,by decide⟩) (atomRight ⟨5561,by decide⟩) := by
  have hs : atomSpan ⟨5561,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5561,by decide⟩ = (⟨3654349183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5561,by decide⟩ = (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5561_0_0j0
  · exact n5561_0_0j1
  · exact n5561_0_0j2
  · exact n5561_0_0j3
  · exact n5561_0_0j4
  · exact n5561_0_0j5
  · exact n5561_0_0j6
  · exact n5561_0_0j7
  · exact n5561_0_0j8
  · exact n5561_0_0j9
  · exact n5561_0_0j10
private theorem n5562_0_0j0 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t0
private theorem n5562_0_0j1 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t1
private theorem n5562_0_0j2 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t2
private theorem n5562_0_0j3 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t3
private theorem n5562_0_0j5 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t5
private theorem n5562_0_0j6 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5562_0_0v (fun _ => activeSpan129) n5562_0_0t6
private theorem n5562_0_0j7 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t7
private theorem n5562_0_0j8 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t8
private theorem n5562_0_0j9 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5562_0_0v (by simp) n5562_0_0t9
private theorem n5562_0_0j4 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5562_valid endpointValue5563_valid endpointPass5562_4
private theorem n5562_0_0j10 : SpanFeatureComponent (atomOwner ⟨5562,by decide⟩) 129 (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) (⟨16918573,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5562_valid endpointValue5563_valid endpointPass5562_10
theorem atomReplay5562 : Numerics.SpanFeatureBounds (atomOwner ⟨5562,by decide⟩) (atomSpan ⟨5562,by decide⟩) (atomLeft ⟨5562,by decide⟩) (atomRight ⟨5562,by decide⟩) := by
  have hs : atomSpan ⟨5562,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5562,by decide⟩ = (⟨5847008609,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5562,by decide⟩ = (⟨16918573,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5562_0_0j0
  · exact n5562_0_0j1
  · exact n5562_0_0j2
  · exact n5562_0_0j3
  · exact n5562_0_0j4
  · exact n5562_0_0j5
  · exact n5562_0_0j6
  · exact n5562_0_0j7
  · exact n5562_0_0j8
  · exact n5562_0_0j9
  · exact n5562_0_0j10
private theorem n5563_0_0j0 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t0
private theorem n5563_0_0j1 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t1
private theorem n5563_0_0j2 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t2
private theorem n5563_0_0j3 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t3
private theorem n5563_0_0j5 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t5
private theorem n5563_0_0j6 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5563_0_0v (fun _ => activeSpan129) n5563_0_0t6
private theorem n5563_0_0j7 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t7
private theorem n5563_0_0j8 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t8
private theorem n5563_0_0j9 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5563_0_0v (by simp) n5563_0_0t9
private theorem n5563_0_0j4 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5563_valid endpointValue5564_valid endpointPass5563_4
private theorem n5563_0_0j10 : SpanFeatureComponent (atomOwner ⟨5563,by decide⟩) 129 (⟨16918573,26214400,by decide,by decide⟩ : ℚ) (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5563_valid endpointValue5564_valid endpointPass5563_10
theorem atomReplay5563 : Numerics.SpanFeatureBounds (atomOwner ⟨5563,by decide⟩) (atomSpan ⟨5563,by decide⟩) (atomLeft ⟨5563,by decide⟩) (atomRight ⟨5563,by decide⟩) := by
  have hs : atomSpan ⟨5563,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5563,by decide⟩ = (⟨16918573,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5563,by decide⟩ = (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5563_0_0j0
  · exact n5563_0_0j1
  · exact n5563_0_0j2
  · exact n5563_0_0j3
  · exact n5563_0_0j4
  · exact n5563_0_0j5
  · exact n5563_0_0j6
  · exact n5563_0_0j7
  · exact n5563_0_0j8
  · exact n5563_0_0j9
  · exact n5563_0_0j10
private theorem n5564_0_0j0 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t0
private theorem n5564_0_0j1 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t1
private theorem n5564_0_0j2 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t2
private theorem n5564_0_0j3 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t3
private theorem n5564_0_0j5 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t5
private theorem n5564_0_0j6 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5564_0_0v (fun _ => activeSpan129) n5564_0_0t6
private theorem n5564_0_0j7 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t7
private theorem n5564_0_0j8 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t8
private theorem n5564_0_0j9 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5564_0_0v (by simp) n5564_0_0t9
private theorem n5564_0_0j4 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5564_valid endpointValue5565_valid endpointPass5564_4
private theorem n5564_0_0j10 : SpanFeatureComponent (atomOwner ⟨5564,by decide⟩) 129 (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5564_valid endpointValue5565_valid endpointPass5564_10
theorem atomReplay5564 : Numerics.SpanFeatureBounds (atomOwner ⟨5564,by decide⟩) (atomSpan ⟨5564,by decide⟩) (atomLeft ⟨5564,by decide⟩) (atomRight ⟨5564,by decide⟩) := by
  have hs : atomSpan ⟨5564,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5564,by decide⟩ = (⟨5847109351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5564,by decide⟩ = (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5564_0_0j0
  · exact n5564_0_0j1
  · exact n5564_0_0j2
  · exact n5564_0_0j3
  · exact n5564_0_0j4
  · exact n5564_0_0j5
  · exact n5564_0_0j6
  · exact n5564_0_0j7
  · exact n5564_0_0j8
  · exact n5564_0_0j9
  · exact n5564_0_0j10
private theorem n5565_0_0j0 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t0
private theorem n5565_0_0j1 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t1
private theorem n5565_0_0j2 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t2
private theorem n5565_0_0j3 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t3
private theorem n5565_0_0j5 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t5
private theorem n5565_0_0j6 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5565_0_0v (fun _ => activeSpan129) n5565_0_0t6
private theorem n5565_0_0j7 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t7
private theorem n5565_0_0j8 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t8
private theorem n5565_0_0j9 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5565_0_0v (by simp) n5565_0_0t9
private theorem n5565_0_0j4 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5565_valid endpointValue5566_valid endpointPass5565_4
private theorem n5565_0_0j10 : SpanFeatureComponent (atomOwner ⟨5565,by decide⟩) 129 (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5565_valid endpointValue5566_valid endpointPass5565_10
theorem atomReplay5565 : Numerics.SpanFeatureBounds (atomOwner ⟨5565,by decide⟩) (atomSpan ⟨5565,by decide⟩) (atomLeft ⟨5565,by decide⟩) (atomRight ⟨5565,by decide⟩) := by
  have hs : atomSpan ⟨5565,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5565,by decide⟩ = (⟨3654475109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5565,by decide⟩ = (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5565_0_0j0
  · exact n5565_0_0j1
  · exact n5565_0_0j2
  · exact n5565_0_0j3
  · exact n5565_0_0j4
  · exact n5565_0_0j5
  · exact n5565_0_0j6
  · exact n5565_0_0j7
  · exact n5565_0_0j8
  · exact n5565_0_0j9
  · exact n5565_0_0j10
private theorem n5566_0_0j0 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t0
private theorem n5566_0_0j1 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t1
private theorem n5566_0_0j2 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t2
private theorem n5566_0_0j3 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t3
private theorem n5566_0_0j5 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t5
private theorem n5566_0_0j6 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5566_0_0v (fun _ => activeSpan129) n5566_0_0t6
private theorem n5566_0_0j7 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t7
private theorem n5566_0_0j8 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t8
private theorem n5566_0_0j9 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5566_0_0v (by simp) n5566_0_0t9
private theorem n5566_0_0j4 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5566_valid endpointValue5567_valid endpointPass5566_4
private theorem n5566_0_0j10 : SpanFeatureComponent (atomOwner ⟨5566,by decide⟩) 129 (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) (⟨2284087,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5566_valid endpointValue5567_valid endpointPass5566_10
theorem atomReplay5566 : Numerics.SpanFeatureBounds (atomOwner ⟨5566,by decide⟩) (atomSpan ⟨5566,by decide⟩) (atomLeft ⟨5566,by decide⟩) (atomRight ⟨5566,by decide⟩) := by
  have hs : atomSpan ⟨5566,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5566,by decide⟩ = (⟨1082816907,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5566,by decide⟩ = (⟨2284087,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5566_0_0j0
  · exact n5566_0_0j1
  · exact n5566_0_0j2
  · exact n5566_0_0j3
  · exact n5566_0_0j4
  · exact n5566_0_0j5
  · exact n5566_0_0j6
  · exact n5566_0_0j7
  · exact n5566_0_0j8
  · exact n5566_0_0j9
  · exact n5566_0_0j10
private theorem n5567_0_0j0 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t0
private theorem n5567_0_0j1 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t1
private theorem n5567_0_0j2 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t2
private theorem n5567_0_0j3 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t3
private theorem n5567_0_0j5 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t5
private theorem n5567_0_0j6 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5567_0_0v (fun _ => activeSpan129) n5567_0_0t6
private theorem n5567_0_0j7 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t7
private theorem n5567_0_0j8 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t8
private theorem n5567_0_0j9 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5567_0_0v (by simp) n5567_0_0t9
private theorem n5567_0_0j4 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5567_valid endpointValue5568_valid endpointPass5567_4
private theorem n5567_0_0j10 : SpanFeatureComponent (atomOwner ⟨5567,by decide⟩) 129 (⟨2284087,3538944,by decide,by decide⟩ : ℚ) (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5567_valid endpointValue5568_valid endpointPass5567_10
theorem atomReplay5567 : Numerics.SpanFeatureBounds (atomOwner ⟨5567,by decide⟩) (atomSpan ⟨5567,by decide⟩) (atomLeft ⟨5567,by decide⟩) (atomRight ⟨5567,by decide⟩) := by
  have hs : atomSpan ⟨5567,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5567,by decide⟩ = (⟨2284087,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5567,by decide⟩ = (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5567_0_0j0
  · exact n5567_0_0j1
  · exact n5567_0_0j2
  · exact n5567_0_0j3
  · exact n5567_0_0j4
  · exact n5567_0_0j5
  · exact n5567_0_0j6
  · exact n5567_0_0j7
  · exact n5567_0_0j8
  · exact n5567_0_0j9
  · exact n5567_0_0j10

theorem replayPart173 : CoversIndices AtomReplayed 5536 5568 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5536 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5536
  · intro h
    exact atomReplay5537
  · intro h
    exact atomReplay5538
  · intro h
    exact atomReplay5539
  · intro h
    exact atomReplay5540
  · intro h
    exact atomReplay5541
  · intro h
    exact atomReplay5542
  · intro h
    exact atomReplay5543
  · intro h
    exact atomReplay5544
  · intro h
    exact atomReplay5545
  · intro h
    exact atomReplay5546
  · intro h
    exact atomReplay5547
  · intro h
    exact atomReplay5548
  · intro h
    exact atomReplay5549
  · intro h
    exact atomReplay5550
  · intro h
    exact atomReplay5551
  · intro h
    exact atomReplay5552
  · intro h
    exact atomReplay5553
  · intro h
    exact atomReplay5554
  · intro h
    exact atomReplay5555
  · intro h
    exact atomReplay5556
  · intro h
    exact atomReplay5557
  · intro h
    exact atomReplay5558
  · intro h
    exact atomReplay5559
  · intro h
    exact atomReplay5560
  · intro h
    exact atomReplay5561
  · intro h
    exact atomReplay5562
  · intro h
    exact atomReplay5563
  · intro h
    exact atomReplay5564
  · intro h
    exact atomReplay5565
  · intro h
    exact atomReplay5566
  · intro h
    exact atomReplay5567
end Frankl.CertificateFeature
