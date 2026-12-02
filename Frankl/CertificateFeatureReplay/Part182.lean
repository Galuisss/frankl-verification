import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part182
import Frankl.CertificateFeatureReplay.Part180
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5824_0_0j0 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t0
private theorem n5824_0_0j1 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t1
private theorem n5824_0_0j2 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t2
private theorem n5824_0_0j3 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t3
private theorem n5824_0_0j5 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t5
private theorem n5824_0_0j6 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5824_0_0v (fun _ => activeSpan129) n5824_0_0t6
private theorem n5824_0_0j7 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t7
private theorem n5824_0_0j8 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t8
private theorem n5824_0_0j9 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5824_0_0v (by simp) n5824_0_0t9
private theorem n5824_0_0j4 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5824_valid endpointValue5825_valid endpointPass5824_4
private theorem n5824_0_0j10 : SpanFeatureComponent (atomOwner ⟨5824,by decide⟩) 129 (⟨217294433,335544320,by decide,by decide⟩ : ℚ) (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5824_valid endpointValue5825_valid endpointPass5824_10
theorem atomReplay5824 : Numerics.SpanFeatureBounds (atomOwner ⟨5824,by decide⟩) (atomSpan ⟨5824,by decide⟩) (atomLeft ⟨5824,by decide⟩) (atomRight ⟨5824,by decide⟩) := by
  have hs : atomSpan ⟨5824,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5824,by decide⟩ = (⟨217294433,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5824,by decide⟩ = (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5824_0_0j0
  · exact n5824_0_0j1
  · exact n5824_0_0j2
  · exact n5824_0_0j3
  · exact n5824_0_0j4
  · exact n5824_0_0j5
  · exact n5824_0_0j6
  · exact n5824_0_0j7
  · exact n5824_0_0j8
  · exact n5824_0_0j9
  · exact n5824_0_0j10
private theorem n5825_0_0j0 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t0
private theorem n5825_0_0j1 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t1
private theorem n5825_0_0j2 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t2
private theorem n5825_0_0j3 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t3
private theorem n5825_0_0j5 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t5
private theorem n5825_0_0j6 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5825_0_0v (fun _ => activeSpan129) n5825_0_0t6
private theorem n5825_0_0j7 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t7
private theorem n5825_0_0j8 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t8
private theorem n5825_0_0j9 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5825_0_0v (by simp) n5825_0_0t9
private theorem n5825_0_0j4 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5825_valid endpointValue5826_valid endpointPass5825_4
private theorem n5825_0_0j10 : SpanFeatureComponent (atomOwner ⟨5825,by decide⟩) 129 (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5825_valid endpointValue5826_valid endpointPass5825_10
theorem atomReplay5825 : Numerics.SpanFeatureBounds (atomOwner ⟨5825,by decide⟩) (atomSpan ⟨5825,by decide⟩) (atomLeft ⟨5825,by decide⟩) (atomRight ⟨5825,by decide⟩) := by
  have hs : atomSpan ⟨5825,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5825,by decide⟩ = (⟨3666898819,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5825,by decide⟩ = (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5825_0_0j0
  · exact n5825_0_0j1
  · exact n5825_0_0j2
  · exact n5825_0_0j3
  · exact n5825_0_0j4
  · exact n5825_0_0j5
  · exact n5825_0_0j6
  · exact n5825_0_0j7
  · exact n5825_0_0j8
  · exact n5825_0_0j9
  · exact n5825_0_0j10
private theorem n5826_0_0j0 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t0
private theorem n5826_0_0j1 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t1
private theorem n5826_0_0j2 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t2
private theorem n5826_0_0j3 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t3
private theorem n5826_0_0j5 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t5
private theorem n5826_0_0j6 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5826_0_0v (fun _ => activeSpan129) n5826_0_0t6
private theorem n5826_0_0j7 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t7
private theorem n5826_0_0j8 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t8
private theorem n5826_0_0j9 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5826_0_0v (by simp) n5826_0_0t9
private theorem n5826_0_0j4 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5826_valid endpointValue5827_valid endpointPass5826_4
private theorem n5826_0_0j10 : SpanFeatureComponent (atomOwner ⟨5826,by decide⟩) 129 (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) (⟨3395379,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5826_valid endpointValue5827_valid endpointPass5826_10
theorem atomReplay5826 : Numerics.SpanFeatureBounds (atomOwner ⟨5826,by decide⟩) (atomSpan ⟨5826,by decide⟩) (atomLeft ⟨5826,by decide⟩) (atomRight ⟨5826,by decide⟩) := by
  have hs : atomSpan ⟨5826,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5826,by decide⟩ = (⟨29335632589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5826,by decide⟩ = (⟨3395379,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5826_0_0j0
  · exact n5826_0_0j1
  · exact n5826_0_0j2
  · exact n5826_0_0j3
  · exact n5826_0_0j4
  · exact n5826_0_0j5
  · exact n5826_0_0j6
  · exact n5826_0_0j7
  · exact n5826_0_0j8
  · exact n5826_0_0j9
  · exact n5826_0_0j10
private theorem n5827_0_0j0 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t0
private theorem n5827_0_0j1 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t1
private theorem n5827_0_0j2 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t2
private theorem n5827_0_0j3 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t3
private theorem n5827_0_0j5 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t5
private theorem n5827_0_0j6 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5827_0_0v (fun _ => activeSpan129) n5827_0_0t6
private theorem n5827_0_0j7 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t7
private theorem n5827_0_0j8 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t8
private theorem n5827_0_0j9 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5827_0_0v (by simp) n5827_0_0t9
private theorem n5827_0_0j4 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5827_valid endpointValue5828_valid endpointPass5827_4
private theorem n5827_0_0j10 : SpanFeatureComponent (atomOwner ⟨5827,by decide⟩) 129 (⟨3395379,5242880,by decide,by decide⟩ : ℚ) (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5827_valid endpointValue5828_valid endpointPass5827_10
theorem atomReplay5827 : Numerics.SpanFeatureBounds (atomOwner ⟨5827,by decide⟩) (atomSpan ⟨5827,by decide⟩) (atomLeft ⟨5827,by decide⟩) (atomRight ⟨5827,by decide⟩) := by
  have hs : atomSpan ⟨5827,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5827,by decide⟩ = (⟨3395379,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5827,by decide⟩ = (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5827_0_0j0
  · exact n5827_0_0j1
  · exact n5827_0_0j2
  · exact n5827_0_0j3
  · exact n5827_0_0j4
  · exact n5827_0_0j5
  · exact n5827_0_0j6
  · exact n5827_0_0j7
  · exact n5827_0_0j8
  · exact n5827_0_0j9
  · exact n5827_0_0j10
private theorem n5828_0_0j0 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t0
private theorem n5828_0_0j1 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t1
private theorem n5828_0_0j2 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t2
private theorem n5828_0_0j3 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t3
private theorem n5828_0_0j5 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t5
private theorem n5828_0_0j6 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5828_0_0v (fun _ => activeSpan129) n5828_0_0t6
private theorem n5828_0_0j7 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t7
private theorem n5828_0_0j8 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t8
private theorem n5828_0_0j9 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5828_0_0v (by simp) n5828_0_0t9
private theorem n5828_0_0j4 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5828_valid endpointValue5829_valid endpointPass5828_4
private theorem n5828_0_0j10 : SpanFeatureComponent (atomOwner ⟨5828,by decide⟩) 129 (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5828_valid endpointValue5829_valid endpointPass5828_10
theorem atomReplay5828 : Numerics.SpanFeatureBounds (atomOwner ⟨5828,by decide⟩) (atomSpan ⟨5828,by decide⟩) (atomLeft ⟨5828,by decide⟩) (atomRight ⟨5828,by decide⟩) := by
  have hs : atomSpan ⟨5828,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5828,by decide⟩ = (⟨29336516459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5828,by decide⟩ = (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5828_0_0j0
  · exact n5828_0_0j1
  · exact n5828_0_0j2
  · exact n5828_0_0j3
  · exact n5828_0_0j4
  · exact n5828_0_0j5
  · exact n5828_0_0j6
  · exact n5828_0_0j7
  · exact n5828_0_0j8
  · exact n5828_0_0j9
  · exact n5828_0_0j10
private theorem n5829_0_0j0 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t0
private theorem n5829_0_0j1 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t1
private theorem n5829_0_0j2 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t2
private theorem n5829_0_0j3 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t3
private theorem n5829_0_0j5 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t5
private theorem n5829_0_0j6 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5829_0_0v (fun _ => activeSpan129) n5829_0_0t6
private theorem n5829_0_0j7 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t7
private theorem n5829_0_0j8 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t8
private theorem n5829_0_0j9 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5829_0_0v (by simp) n5829_0_0t9
private theorem n5829_0_0j4 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5829_valid endpointValue5830_valid endpointPass5829_4
private theorem n5829_0_0j10 : SpanFeatureComponent (atomOwner ⟨5829,by decide⟩) 129 (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5829_valid endpointValue5830_valid endpointPass5829_10
theorem atomReplay5829 : Numerics.SpanFeatureBounds (atomOwner ⟨5829,by decide⟩) (atomSpan ⟨5829,by decide⟩) (atomLeft ⟨5829,by decide⟩) (atomRight ⟨5829,by decide⟩) := by
  have hs : atomSpan ⟨5829,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5829,by decide⟩ = (⟨733423957,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5829,by decide⟩ = (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5829_0_0j0
  · exact n5829_0_0j1
  · exact n5829_0_0j2
  · exact n5829_0_0j3
  · exact n5829_0_0j4
  · exact n5829_0_0j5
  · exact n5829_0_0j6
  · exact n5829_0_0j7
  · exact n5829_0_0j8
  · exact n5829_0_0j9
  · exact n5829_0_0j10
private theorem n5830_0_0j0 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t0
private theorem n5830_0_0j1 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t1
private theorem n5830_0_0j2 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t2
private theorem n5830_0_0j3 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t3
private theorem n5830_0_0j5 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t5
private theorem n5830_0_0j6 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5830_0_0v (fun _ => activeSpan129) n5830_0_0t6
private theorem n5830_0_0j7 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t7
private theorem n5830_0_0j8 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t8
private theorem n5830_0_0j9 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5830_0_0v (by simp) n5830_0_0t9
private theorem n5830_0_0j4 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5830_valid endpointValue5831_valid endpointPass5830_4
private theorem n5830_0_0j10 : SpanFeatureComponent (atomOwner ⟨5830,by decide⟩) 129 (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) (⟨7162559,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5830_valid endpointValue5831_valid endpointPass5830_10
theorem atomReplay5830 : Numerics.SpanFeatureBounds (atomOwner ⟨5830,by decide⟩) (atomSpan ⟨5830,by decide⟩) (atomLeft ⟨5830,by decide⟩) (atomRight ⟨5830,by decide⟩) := by
  have hs : atomSpan ⟨5830,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5830,by decide⟩ = (⟨1086570371,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5830,by decide⟩ = (⟨7162559,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5830_0_0j0
  · exact n5830_0_0j1
  · exact n5830_0_0j2
  · exact n5830_0_0j3
  · exact n5830_0_0j4
  · exact n5830_0_0j5
  · exact n5830_0_0j6
  · exact n5830_0_0j7
  · exact n5830_0_0j8
  · exact n5830_0_0j9
  · exact n5830_0_0j10
private theorem n5831_0_0j0 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t0
private theorem n5831_0_0j1 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t1
private theorem n5831_0_0j2 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t2
private theorem n5831_0_0j3 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t3
private theorem n5831_0_0j5 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t5
private theorem n5831_0_0j6 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5831_0_0v (fun _ => activeSpan129) n5831_0_0t6
private theorem n5831_0_0j7 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t7
private theorem n5831_0_0j8 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t8
private theorem n5831_0_0j9 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5831_0_0v (by simp) n5831_0_0t9
private theorem n5831_0_0j4 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5831_valid endpointValue5832_valid endpointPass5831_4
private theorem n5831_0_0j10 : SpanFeatureComponent (atomOwner ⟨5831,by decide⟩) 129 (⟨7162559,11059200,by decide,by decide⟩ : ℚ) (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5831_valid endpointValue5832_valid endpointPass5831_10
theorem atomReplay5831 : Numerics.SpanFeatureBounds (atomOwner ⟨5831,by decide⟩) (atomSpan ⟨5831,by decide⟩) (atomLeft ⟨5831,by decide⟩) (atomRight ⟨5831,by decide⟩) := by
  have hs : atomSpan ⟨5831,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5831,by decide⟩ = (⟨7162559,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5831,by decide⟩ = (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5831_0_0j0
  · exact n5831_0_0j1
  · exact n5831_0_0j2
  · exact n5831_0_0j3
  · exact n5831_0_0j4
  · exact n5831_0_0j5
  · exact n5831_0_0j6
  · exact n5831_0_0j7
  · exact n5831_0_0j8
  · exact n5831_0_0j9
  · exact n5831_0_0j10
private theorem n5832_0_0j0 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t0
private theorem n5832_0_0j1 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t1
private theorem n5832_0_0j2 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t2
private theorem n5832_0_0j3 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t3
private theorem n5832_0_0j5 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t5
private theorem n5832_0_0j6 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5832_0_0v (fun _ => activeSpan129) n5832_0_0t6
private theorem n5832_0_0j7 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t7
private theorem n5832_0_0j8 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t8
private theorem n5832_0_0j9 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5832_0_0v (by simp) n5832_0_0t9
private theorem n5832_0_0j4 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5832_valid endpointValue5833_valid endpointPass5832_4
private theorem n5832_0_0j10 : SpanFeatureComponent (atomOwner ⟨5832,by decide⟩) 129 (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) (⟨135827429,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5832_valid endpointValue5833_valid endpointPass5832_10
theorem atomReplay5832 : Numerics.SpanFeatureBounds (atomOwner ⟨5832,by decide⟩) (atomSpan ⟨5832,by decide⟩) (atomLeft ⟨5832,by decide⟩) (atomRight ⟨5832,by decide⟩) := by
  have hs : atomSpan ⟨5832,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5832,by decide⟩ = (⟨5867656643,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5832,by decide⟩ = (⟨135827429,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5832_0_0j0
  · exact n5832_0_0j1
  · exact n5832_0_0j2
  · exact n5832_0_0j3
  · exact n5832_0_0j4
  · exact n5832_0_0j5
  · exact n5832_0_0j6
  · exact n5832_0_0j7
  · exact n5832_0_0j8
  · exact n5832_0_0j9
  · exact n5832_0_0j10
private theorem n5833_0_0j0 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t0
private theorem n5833_0_0j1 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t1
private theorem n5833_0_0j2 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t2
private theorem n5833_0_0j3 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t3
private theorem n5833_0_0j5 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t5
private theorem n5833_0_0j6 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5833_0_0v (fun _ => activeSpan129) n5833_0_0t6
private theorem n5833_0_0j7 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t7
private theorem n5833_0_0j8 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t8
private theorem n5833_0_0j9 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5833_0_0v (by simp) n5833_0_0t9
private theorem n5833_0_0j4 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5833_valid endpointValue5834_valid endpointPass5833_4
private theorem n5833_0_0j10 : SpanFeatureComponent (atomOwner ⟨5833,by decide⟩) 129 (⟨135827429,209715200,by decide,by decide⟩ : ℚ) (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5833_valid endpointValue5834_valid endpointPass5833_10
theorem atomReplay5833 : Numerics.SpanFeatureBounds (atomOwner ⟨5833,by decide⟩) (atomSpan ⟨5833,by decide⟩) (atomLeft ⟨5833,by decide⟩) (atomRight ⟨5833,by decide⟩) := by
  have hs : atomSpan ⟨5833,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5833,by decide⟩ = (⟨135827429,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5833,by decide⟩ = (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5833_0_0j0
  · exact n5833_0_0j1
  · exact n5833_0_0j2
  · exact n5833_0_0j3
  · exact n5833_0_0j4
  · exact n5833_0_0j5
  · exact n5833_0_0j6
  · exact n5833_0_0j7
  · exact n5833_0_0j8
  · exact n5833_0_0j9
  · exact n5833_0_0j10
private theorem n5834_0_0j0 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t0
private theorem n5834_0_0j1 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t1
private theorem n5834_0_0j2 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t2
private theorem n5834_0_0j3 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t3
private theorem n5834_0_0j5 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t5
private theorem n5834_0_0j6 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5834_0_0v (fun _ => activeSpan129) n5834_0_0t6
private theorem n5834_0_0j7 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t7
private theorem n5834_0_0j8 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t8
private theorem n5834_0_0j9 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5834_0_0v (by simp) n5834_0_0t9
private theorem n5834_0_0j4 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5834_valid endpointValue5835_valid endpointPass5834_4
private theorem n5834_0_0j10 : SpanFeatureComponent (atomOwner ⟨5834,by decide⟩) 129 (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) (⟨458431363,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5834_valid endpointValue5835_valid endpointPass5834_10
theorem atomReplay5834 : Numerics.SpanFeatureBounds (atomOwner ⟨5834,by decide⟩) (atomSpan ⟨5834,by decide⟩) (atomLeft ⟨5834,by decide⟩) (atomRight ⟨5834,by decide⟩) := by
  have hs : atomSpan ⟨5834,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5834,by decide⟩ = (⟨5867833201,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5834,by decide⟩ = (⟨458431363,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5834_0_0j0
  · exact n5834_0_0j1
  · exact n5834_0_0j2
  · exact n5834_0_0j3
  · exact n5834_0_0j4
  · exact n5834_0_0j5
  · exact n5834_0_0j6
  · exact n5834_0_0j7
  · exact n5834_0_0j8
  · exact n5834_0_0j9
  · exact n5834_0_0j10
private theorem n5835_0_0j0 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t0
private theorem n5835_0_0j1 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t1
private theorem n5835_0_0j2 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t2
private theorem n5835_0_0j3 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t3
private theorem n5835_0_0j5 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t5
private theorem n5835_0_0j6 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5835_0_0v (fun _ => activeSpan129) n5835_0_0t6
private theorem n5835_0_0j7 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t7
private theorem n5835_0_0j8 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t8
private theorem n5835_0_0j9 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5835_0_0v (by simp) n5835_0_0t9
private theorem n5835_0_0j4 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5835_valid endpointValue5836_valid endpointPass5835_4
private theorem n5835_0_0j10 : SpanFeatureComponent (atomOwner ⟨5835,by decide⟩) 129 (⟨458431363,707788800,by decide,by decide⟩ : ℚ) (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5835_valid endpointValue5836_valid endpointPass5835_10
theorem atomReplay5835 : Numerics.SpanFeatureBounds (atomOwner ⟨5835,by decide⟩) (atomSpan ⟨5835,by decide⟩) (atomLeft ⟨5835,by decide⟩) (atomRight ⟨5835,by decide⟩) := by
  have hs : atomSpan ⟨5835,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5835,by decide⟩ = (⟨458431363,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5835,by decide⟩ = (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5835_0_0j0
  · exact n5835_0_0j1
  · exact n5835_0_0j2
  · exact n5835_0_0j3
  · exact n5835_0_0j4
  · exact n5835_0_0j5
  · exact n5835_0_0j6
  · exact n5835_0_0j7
  · exact n5835_0_0j8
  · exact n5835_0_0j9
  · exact n5835_0_0j10
private theorem n5836_0_0j0 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t0
private theorem n5836_0_0j1 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t1
private theorem n5836_0_0j2 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t2
private theorem n5836_0_0j3 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t3
private theorem n5836_0_0j5 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t5
private theorem n5836_0_0j6 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5836_0_0v (fun _ => activeSpan129) n5836_0_0t6
private theorem n5836_0_0j7 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t7
private theorem n5836_0_0j8 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t8
private theorem n5836_0_0j9 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5836_0_0v (by simp) n5836_0_0t9
private theorem n5836_0_0j4 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5836_valid endpointValue5837_valid endpointPass5836_4
private theorem n5836_0_0j10 : SpanFeatureComponent (atomOwner ⟨5836,by decide⟩) 129 (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5836_valid endpointValue5837_valid endpointPass5836_10
theorem atomReplay5836 : Numerics.SpanFeatureBounds (atomOwner ⟨5836,by decide⟩) (atomSpan ⟨5836,by decide⟩) (atomLeft ⟨5836,by decide⟩) (atomRight ⟨5836,by decide⟩) := by
  have hs : atomSpan ⟨5836,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5836,by decide⟩ = (⟨1086668457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5836,by decide⟩ = (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5836_0_0j0
  · exact n5836_0_0j1
  · exact n5836_0_0j2
  · exact n5836_0_0j3
  · exact n5836_0_0j4
  · exact n5836_0_0j5
  · exact n5836_0_0j6
  · exact n5836_0_0j7
  · exact n5836_0_0j8
  · exact n5836_0_0j9
  · exact n5836_0_0j10
private theorem n5837_0_0j0 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t0
private theorem n5837_0_0j1 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t1
private theorem n5837_0_0j2 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t2
private theorem n5837_0_0j3 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t3
private theorem n5837_0_0j5 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t5
private theorem n5837_0_0j6 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5837_0_0v (fun _ => activeSpan129) n5837_0_0t6
private theorem n5837_0_0j7 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t7
private theorem n5837_0_0j8 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t8
private theorem n5837_0_0j9 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5837_0_0v (by simp) n5837_0_0t9
private theorem n5837_0_0j4 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5837_valid endpointValue5838_valid endpointPass5837_4
private theorem n5837_0_0j10 : SpanFeatureComponent (atomOwner ⟨5837,by decide⟩) 129 (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5837_valid endpointValue5838_valid endpointPass5837_10
theorem atomReplay5837 : Numerics.SpanFeatureBounds (atomOwner ⟨5837,by decide⟩) (atomSpan ⟨5837,by decide⟩) (atomLeft ⟨5837,by decide⟩) (atomRight ⟨5837,by decide⟩) := by
  have hs : atomSpan ⟨5837,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5837,by decide⟩ = (⟨733512233,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5837,by decide⟩ = (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5837_0_0j0
  · exact n5837_0_0j1
  · exact n5837_0_0j2
  · exact n5837_0_0j3
  · exact n5837_0_0j4
  · exact n5837_0_0j5
  · exact n5837_0_0j6
  · exact n5837_0_0j7
  · exact n5837_0_0j8
  · exact n5837_0_0j9
  · exact n5837_0_0j10
private theorem n5838_0_0j0 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t0
private theorem n5838_0_0j1 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t1
private theorem n5838_0_0j2 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t2
private theorem n5838_0_0j3 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t3
private theorem n5838_0_0j5 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t5
private theorem n5838_0_0j6 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5838_0_0v (fun _ => activeSpan129) n5838_0_0t6
private theorem n5838_0_0j7 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t7
private theorem n5838_0_0j8 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t8
private theorem n5838_0_0j9 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5838_0_0v (by simp) n5838_0_0t9
private theorem n5838_0_0j4 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5838_valid endpointValue5839_valid endpointPass5838_4
private theorem n5838_0_0j10 : SpanFeatureComponent (atomOwner ⟨5838,by decide⟩) 129 (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) (⟨424499,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5838_valid endpointValue5839_valid endpointPass5838_10
theorem atomReplay5838 : Numerics.SpanFeatureBounds (atomOwner ⟨5838,by decide⟩) (atomSpan ⟨5838,by decide⟩) (atomLeft ⟨5838,by decide⟩) (atomRight ⟨5838,by decide⟩) := by
  have hs : atomSpan ⟨5838,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5838,by decide⟩ = (⟨29340930169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5838,by decide⟩ = (⟨424499,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5838_0_0j0
  · exact n5838_0_0j1
  · exact n5838_0_0j2
  · exact n5838_0_0j3
  · exact n5838_0_0j4
  · exact n5838_0_0j5
  · exact n5838_0_0j6
  · exact n5838_0_0j7
  · exact n5838_0_0j8
  · exact n5838_0_0j9
  · exact n5838_0_0j10
private theorem n5839_0_0j0 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t0
private theorem n5839_0_0j1 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t1
private theorem n5839_0_0j2 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t2
private theorem n5839_0_0j3 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t3
private theorem n5839_0_0j5 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t5
private theorem n5839_0_0j6 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5839_0_0v (fun _ => activeSpan129) n5839_0_0t6
private theorem n5839_0_0j7 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t7
private theorem n5839_0_0j8 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t8
private theorem n5839_0_0j9 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5839_0_0v (by simp) n5839_0_0t9
private theorem n5839_0_0j4 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5839_valid endpointValue5840_valid endpointPass5839_4
private theorem n5839_0_0j10 : SpanFeatureComponent (atomOwner ⟨5839,by decide⟩) 129 (⟨424499,655360,by decide,by decide⟩ : ℚ) (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5839_valid endpointValue5840_valid endpointPass5839_10
theorem atomReplay5839 : Numerics.SpanFeatureBounds (atomOwner ⟨5839,by decide⟩) (atomSpan ⟨5839,by decide⟩) (atomLeft ⟨5839,by decide⟩) (atomRight ⟨5839,by decide⟩) := by
  have hs : atomSpan ⟨5839,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5839,by decide⟩ = (⟨424499,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5839,by decide⟩ = (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5839_0_0j0
  · exact n5839_0_0j1
  · exact n5839_0_0j2
  · exact n5839_0_0j3
  · exact n5839_0_0j4
  · exact n5839_0_0j5
  · exact n5839_0_0j6
  · exact n5839_0_0j7
  · exact n5839_0_0j8
  · exact n5839_0_0j9
  · exact n5839_0_0j10
private theorem n5840_0_0j0 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t0
private theorem n5840_0_0j1 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t1
private theorem n5840_0_0j2 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t2
private theorem n5840_0_0j3 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t3
private theorem n5840_0_0j5 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t5
private theorem n5840_0_0j6 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5840_0_0v (fun _ => activeSpan129) n5840_0_0t6
private theorem n5840_0_0j7 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t7
private theorem n5840_0_0j8 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t8
private theorem n5840_0_0j9 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5840_0_0v (by simp) n5840_0_0t9
private theorem n5840_0_0j4 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5840_valid endpointValue5841_valid endpointPass5840_4
private theorem n5840_0_0j10 : SpanFeatureComponent (atomOwner ⟨5840,by decide⟩) 129 (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5840_valid endpointValue5841_valid endpointPass5840_10
theorem atomReplay5840 : Numerics.SpanFeatureBounds (atomOwner ⟨5840,by decide⟩) (atomSpan ⟨5840,by decide⟩) (atomLeft ⟨5840,by decide⟩) (atomRight ⟨5840,by decide⟩) := by
  have hs : atomSpan ⟨5840,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5840,by decide⟩ = (⟨29341811447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5840,by decide⟩ = (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5840_0_0j0
  · exact n5840_0_0j1
  · exact n5840_0_0j2
  · exact n5840_0_0j3
  · exact n5840_0_0j4
  · exact n5840_0_0j5
  · exact n5840_0_0j6
  · exact n5840_0_0j7
  · exact n5840_0_0j8
  · exact n5840_0_0j9
  · exact n5840_0_0j10
private theorem n5841_0_0j0 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t0
private theorem n5841_0_0j1 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t1
private theorem n5841_0_0j2 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t2
private theorem n5841_0_0j3 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t3
private theorem n5841_0_0j5 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t5
private theorem n5841_0_0j6 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5841_0_0v (fun _ => activeSpan129) n5841_0_0t6
private theorem n5841_0_0j7 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t7
private theorem n5841_0_0j8 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t8
private theorem n5841_0_0j9 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5841_0_0v (by simp) n5841_0_0t9
private theorem n5841_0_0j4 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5841_valid endpointValue5842_valid endpointPass5841_4
private theorem n5841_0_0j10 : SpanFeatureComponent (atomOwner ⟨5841,by decide⟩) 129 (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) (⟨43470655,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5841_valid endpointValue5842_valid endpointPass5841_10
theorem atomReplay5841 : Numerics.SpanFeatureBounds (atomOwner ⟨5841,by decide⟩) (atomSpan ⟨5841,by decide⟩) (atomLeft ⟨5841,by decide⟩) (atomRight ⟨5841,by decide⟩) := by
  have hs : atomSpan ⟨5841,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5841,by decide⟩ = (⟨3667781483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5841,by decide⟩ = (⟨43470655,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5841_0_0j0
  · exact n5841_0_0j1
  · exact n5841_0_0j2
  · exact n5841_0_0j3
  · exact n5841_0_0j4
  · exact n5841_0_0j5
  · exact n5841_0_0j6
  · exact n5841_0_0j7
  · exact n5841_0_0j8
  · exact n5841_0_0j9
  · exact n5841_0_0j10
private theorem n5842_0_0j0 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t0
private theorem n5842_0_0j1 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t1
private theorem n5842_0_0j2 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t2
private theorem n5842_0_0j3 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t3
private theorem n5842_0_0j5 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t5
private theorem n5842_0_0j6 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5842_0_0v (fun _ => activeSpan129) n5842_0_0t6
private theorem n5842_0_0j7 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t7
private theorem n5842_0_0j8 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t8
private theorem n5842_0_0j9 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5842_0_0v (by simp) n5842_0_0t9
private theorem n5842_0_0j4 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5842_valid endpointValue5843_valid endpointPass5842_4
private theorem n5842_0_0j10 : SpanFeatureComponent (atomOwner ⟨5842,by decide⟩) 129 (⟨43470655,67108864,by decide,by decide⟩ : ℚ) (⟨458486441,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5842_valid endpointValue5843_valid endpointPass5842_10
theorem atomReplay5842 : Numerics.SpanFeatureBounds (atomOwner ⟨5842,by decide⟩) (atomSpan ⟨5842,by decide⟩) (atomLeft ⟨5842,by decide⟩) (atomRight ⟨5842,by decide⟩) := by
  have hs : atomSpan ⟨5842,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5842,by decide⟩ = (⟨43470655,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5842,by decide⟩ = (⟨458486441,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5842_0_0j0
  · exact n5842_0_0j1
  · exact n5842_0_0j2
  · exact n5842_0_0j3
  · exact n5842_0_0j4
  · exact n5842_0_0j5
  · exact n5842_0_0j6
  · exact n5842_0_0j7
  · exact n5842_0_0j8
  · exact n5842_0_0j9
  · exact n5842_0_0j10
private theorem n5843_0_0j0 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t0
private theorem n5843_0_0j1 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t1
private theorem n5843_0_0j2 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t2
private theorem n5843_0_0j3 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t3
private theorem n5843_0_0j5 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t5
private theorem n5843_0_0j6 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5843_0_0v (fun _ => activeSpan129) n5843_0_0t6
private theorem n5843_0_0j7 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t7
private theorem n5843_0_0j8 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t8
private theorem n5843_0_0j9 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5843_0_0v (by simp) n5843_0_0t9
private theorem n5843_0_0j4 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5843_valid endpointValue5844_valid endpointPass5843_4
private theorem n5843_0_0j10 : SpanFeatureComponent (atomOwner ⟨5843,by decide⟩) 129 (⟨458486441,707788800,by decide,by decide⟩ : ℚ) (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5843_valid endpointValue5844_valid endpointPass5843_10
theorem atomReplay5843 : Numerics.SpanFeatureBounds (atomOwner ⟨5843,by decide⟩) (atomSpan ⟨5843,by decide⟩) (atomLeft ⟨5843,by decide⟩) (atomRight ⟨5843,by decide⟩) := by
  have hs : atomSpan ⟨5843,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5843,by decide⟩ = (⟨458486441,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5843,by decide⟩ = (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5843_0_0j0
  · exact n5843_0_0j1
  · exact n5843_0_0j2
  · exact n5843_0_0j3
  · exact n5843_0_0j4
  · exact n5843_0_0j5
  · exact n5843_0_0j6
  · exact n5843_0_0j7
  · exact n5843_0_0j8
  · exact n5843_0_0j9
  · exact n5843_0_0j10
private theorem n5844_0_0j0 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t0
private theorem n5844_0_0j1 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t1
private theorem n5844_0_0j2 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t2
private theorem n5844_0_0j3 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t3
private theorem n5844_0_0j5 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t5
private theorem n5844_0_0j6 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5844_0_0v (fun _ => activeSpan129) n5844_0_0t6
private theorem n5844_0_0j7 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t7
private theorem n5844_0_0j8 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t8
private theorem n5844_0_0j9 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5844_0_0v (by simp) n5844_0_0t9
private theorem n5844_0_0j4 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5844_valid endpointValue5845_valid endpointPass5844_4
private theorem n5844_0_0j10 : SpanFeatureComponent (atomOwner ⟨5844,by decide⟩) 129 (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) (⟨135851907,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5844_valid endpointValue5845_valid endpointPass5844_10
theorem atomReplay5844 : Numerics.SpanFeatureBounds (atomOwner ⟨5844,by decide⟩) (atomSpan ⟨5844,by decide⟩) (atomLeft ⟨5844,by decide⟩) (atomRight ⟨5844,by decide⟩) := by
  have hs : atomSpan ⟨5844,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5844,by decide⟩ = (⟨5868714431,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5844,by decide⟩ = (⟨135851907,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5844_0_0j0
  · exact n5844_0_0j1
  · exact n5844_0_0j2
  · exact n5844_0_0j3
  · exact n5844_0_0j4
  · exact n5844_0_0j5
  · exact n5844_0_0j6
  · exact n5844_0_0j7
  · exact n5844_0_0j8
  · exact n5844_0_0j9
  · exact n5844_0_0j10
private theorem n5845_0_0j0 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t0
private theorem n5845_0_0j1 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t1
private theorem n5845_0_0j2 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t2
private theorem n5845_0_0j3 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t3
private theorem n5845_0_0j5 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t5
private theorem n5845_0_0j6 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5845_0_0v (fun _ => activeSpan129) n5845_0_0t6
private theorem n5845_0_0j7 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t7
private theorem n5845_0_0j8 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t8
private theorem n5845_0_0j9 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5845_0_0v (by simp) n5845_0_0t9
private theorem n5845_0_0j4 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5845_valid endpointValue5846_valid endpointPass5845_4
private theorem n5845_0_0j10 : SpanFeatureComponent (atomOwner ⟨5845,by decide⟩) 129 (⟨135851907,209715200,by decide,by decide⟩ : ℚ) (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5845_valid endpointValue5846_valid endpointPass5845_10
theorem atomReplay5845 : Numerics.SpanFeatureBounds (atomOwner ⟨5845,by decide⟩) (atomSpan ⟨5845,by decide⟩) (atomLeft ⟨5845,by decide⟩) (atomRight ⟨5845,by decide⟩) := by
  have hs : atomSpan ⟨5845,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5845,by decide⟩ = (⟨135851907,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5845,by decide⟩ = (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5845_0_0j0
  · exact n5845_0_0j1
  · exact n5845_0_0j2
  · exact n5845_0_0j3
  · exact n5845_0_0j4
  · exact n5845_0_0j5
  · exact n5845_0_0j6
  · exact n5845_0_0j7
  · exact n5845_0_0j8
  · exact n5845_0_0j9
  · exact n5845_0_0j10
private theorem n5846_0_0j0 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t0
private theorem n5846_0_0j1 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t1
private theorem n5846_0_0j2 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t2
private theorem n5846_0_0j3 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t3
private theorem n5846_0_0j5 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t5
private theorem n5846_0_0j6 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5846_0_0v (fun _ => activeSpan129) n5846_0_0t6
private theorem n5846_0_0j7 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t7
private theorem n5846_0_0j8 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t8
private theorem n5846_0_0j9 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5846_0_0v (by simp) n5846_0_0t9
private theorem n5846_0_0j4 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5846_valid endpointValue5847_valid endpointPass5846_4
private theorem n5846_0_0j10 : SpanFeatureComponent (atomOwner ⟨5846,by decide⟩) 129 (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) (⟨179107,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5846_valid endpointValue5847_valid endpointPass5846_10
theorem atomReplay5846 : Numerics.SpanFeatureBounds (atomOwner ⟨5846,by decide⟩) (atomSpan ⟨5846,by decide⟩) (atomLeft ⟨5846,by decide⟩) (atomRight ⟨5846,by decide⟩) := by
  have hs : atomSpan ⟨5846,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5846,by decide⟩ = (⟨29344451489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5846,by decide⟩ = (⟨179107,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5846_0_0j0
  · exact n5846_0_0j1
  · exact n5846_0_0j2
  · exact n5846_0_0j3
  · exact n5846_0_0j4
  · exact n5846_0_0j5
  · exact n5846_0_0j6
  · exact n5846_0_0j7
  · exact n5846_0_0j8
  · exact n5846_0_0j9
  · exact n5846_0_0j10
private theorem n5847_0_0j0 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t0
private theorem n5847_0_0j1 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t1
private theorem n5847_0_0j2 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t2
private theorem n5847_0_0j3 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t3
private theorem n5847_0_0j5 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t5
private theorem n5847_0_0j6 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5847_0_0v (fun _ => activeSpan129) n5847_0_0t6
private theorem n5847_0_0j7 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t7
private theorem n5847_0_0j8 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t8
private theorem n5847_0_0j9 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5847_0_0v (by simp) n5847_0_0t9
private theorem n5847_0_0j4 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5847_valid endpointValue5848_valid endpointPass5847_4
private theorem n5847_0_0j10 : SpanFeatureComponent (atomOwner ⟨5847,by decide⟩) 129 (⟨179107,276480,by decide,by decide⟩ : ℚ) (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5847_valid endpointValue5848_valid endpointPass5847_10
theorem atomReplay5847 : Numerics.SpanFeatureBounds (atomOwner ⟨5847,by decide⟩) (atomSpan ⟨5847,by decide⟩) (atomLeft ⟨5847,by decide⟩) (atomRight ⟨5847,by decide⟩) := by
  have hs : atomSpan ⟨5847,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5847,by decide⟩ = (⟨179107,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5847,by decide⟩ = (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5847_0_0j0
  · exact n5847_0_0j1
  · exact n5847_0_0j2
  · exact n5847_0_0j3
  · exact n5847_0_0j4
  · exact n5847_0_0j5
  · exact n5847_0_0j6
  · exact n5847_0_0j7
  · exact n5847_0_0j8
  · exact n5847_0_0j9
  · exact n5847_0_0j10
private theorem n5848_0_0j0 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t0
private theorem n5848_0_0j1 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t1
private theorem n5848_0_0j2 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t2
private theorem n5848_0_0j3 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t3
private theorem n5848_0_0j5 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t5
private theorem n5848_0_0j6 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5848_0_0v (fun _ => activeSpan129) n5848_0_0t6
private theorem n5848_0_0j7 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t7
private theorem n5848_0_0j8 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t8
private theorem n5848_0_0j9 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5848_0_0v (by simp) n5848_0_0t9
private theorem n5848_0_0j4 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5848_valid endpointValue5849_valid endpointPass5848_4
private theorem n5848_0_0j10 : SpanFeatureComponent (atomOwner ⟨5848,by decide⟩) 129 (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5848_valid endpointValue5849_valid endpointPass5848_10
theorem atomReplay5848 : Numerics.SpanFeatureBounds (atomOwner ⟨5848,by decide⟩) (atomSpan ⟨5848,by decide⟩) (atomLeft ⟨5848,by decide⟩) (atomRight ⟨5848,by decide⟩) := by
  have hs : atomSpan ⟨5848,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5848,by decide⟩ = (⟨1086864077,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5848,by decide⟩ = (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5848_0_0j0
  · exact n5848_0_0j1
  · exact n5848_0_0j2
  · exact n5848_0_0j3
  · exact n5848_0_0j4
  · exact n5848_0_0j5
  · exact n5848_0_0j6
  · exact n5848_0_0j7
  · exact n5848_0_0j8
  · exact n5848_0_0j9
  · exact n5848_0_0j10
private theorem n5849_0_0j0 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t0
private theorem n5849_0_0j1 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t1
private theorem n5849_0_0j2 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t2
private theorem n5849_0_0j3 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t3
private theorem n5849_0_0j5 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t5
private theorem n5849_0_0j6 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5849_0_0v (fun _ => activeSpan129) n5849_0_0t6
private theorem n5849_0_0j7 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t7
private theorem n5849_0_0j8 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t8
private theorem n5849_0_0j9 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5849_0_0v (by simp) n5849_0_0t9
private theorem n5849_0_0j4 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5849_valid endpointValue5850_valid endpointPass5849_4
private theorem n5849_0_0j10 : SpanFeatureComponent (atomOwner ⟨5849,by decide⟩) 129 (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5849_valid endpointValue5850_valid endpointPass5849_10
theorem atomReplay5849 : Numerics.SpanFeatureBounds (atomOwner ⟨5849,by decide⟩) (atomSpan ⟨5849,by decide⟩) (atomLeft ⟨5849,by decide⟩) (atomRight ⟨5849,by decide⟩) := by
  have hs : atomSpan ⟨5849,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5849,by decide⟩ = (⟨733644227,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5849,by decide⟩ = (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5849_0_0j0
  · exact n5849_0_0j1
  · exact n5849_0_0j2
  · exact n5849_0_0j3
  · exact n5849_0_0j4
  · exact n5849_0_0j5
  · exact n5849_0_0j6
  · exact n5849_0_0j7
  · exact n5849_0_0j8
  · exact n5849_0_0j9
  · exact n5849_0_0j10
private theorem n5850_0_0j0 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t0
private theorem n5850_0_0j1 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t1
private theorem n5850_0_0j2 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t2
private theorem n5850_0_0j3 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t3
private theorem n5850_0_0j5 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t5
private theorem n5850_0_0j6 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5850_0_0v (fun _ => activeSpan129) n5850_0_0t6
private theorem n5850_0_0j7 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t7
private theorem n5850_0_0j8 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t8
private theorem n5850_0_0j9 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5850_0_0v (by simp) n5850_0_0t9
private theorem n5850_0_0j4 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5850_valid endpointValue5851_valid endpointPass5850_4
private theorem n5850_0_0j10 : SpanFeatureComponent (atomOwner ⟨5850,by decide⟩) 129 (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) (⟨16983013,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5850_valid endpointValue5851_valid endpointPass5850_10
theorem atomReplay5850 : Numerics.SpanFeatureBounds (atomOwner ⟨5850,by decide⟩) (atomSpan ⟨5850,by decide⟩) (atomLeft ⟨5850,by decide⟩) (atomRight ⟨5850,by decide⟩) := by
  have hs : atomSpan ⟨5850,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5850,by decide⟩ = (⟨29346207877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5850,by decide⟩ = (⟨16983013,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5850_0_0j0
  · exact n5850_0_0j1
  · exact n5850_0_0j2
  · exact n5850_0_0j3
  · exact n5850_0_0j4
  · exact n5850_0_0j5
  · exact n5850_0_0j6
  · exact n5850_0_0j7
  · exact n5850_0_0j8
  · exact n5850_0_0j9
  · exact n5850_0_0j10
private theorem n5851_0_0j0 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t0
private theorem n5851_0_0j1 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t1
private theorem n5851_0_0j2 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t2
private theorem n5851_0_0j3 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t3
private theorem n5851_0_0j5 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t5
private theorem n5851_0_0j6 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5851_0_0v (fun _ => activeSpan129) n5851_0_0t6
private theorem n5851_0_0j7 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t7
private theorem n5851_0_0j8 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t8
private theorem n5851_0_0j9 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5851_0_0v (by simp) n5851_0_0t9
private theorem n5851_0_0j4 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5851_valid endpointValue5852_valid endpointPass5851_4
private theorem n5851_0_0j10 : SpanFeatureComponent (atomOwner ⟨5851,by decide⟩) 129 (⟨16983013,26214400,by decide,by decide⟩ : ℚ) (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5851_valid endpointValue5852_valid endpointPass5851_10
theorem atomReplay5851 : Numerics.SpanFeatureBounds (atomOwner ⟨5851,by decide⟩) (atomSpan ⟨5851,by decide⟩) (atomLeft ⟨5851,by decide⟩) (atomRight ⟨5851,by decide⟩) := by
  have hs : atomSpan ⟨5851,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5851,by decide⟩ = (⟨16983013,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5851,by decide⟩ = (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5851_0_0j0
  · exact n5851_0_0j1
  · exact n5851_0_0j2
  · exact n5851_0_0j3
  · exact n5851_0_0j4
  · exact n5851_0_0j5
  · exact n5851_0_0j6
  · exact n5851_0_0j7
  · exact n5851_0_0j8
  · exact n5851_0_0j9
  · exact n5851_0_0j10
private theorem n5852_0_0j0 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t0
private theorem n5852_0_0j1 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t1
private theorem n5852_0_0j2 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t2
private theorem n5852_0_0j3 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t3
private theorem n5852_0_0j5 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t5
private theorem n5852_0_0j6 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5852_0_0v (fun _ => activeSpan129) n5852_0_0t6
private theorem n5852_0_0j7 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t7
private theorem n5852_0_0j8 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t8
private theorem n5852_0_0j9 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5852_0_0v (by simp) n5852_0_0t9
private theorem n5852_0_0j4 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5852_valid endpointValue5853_valid endpointPass5852_4
private theorem n5852_0_0j10 : SpanFeatureComponent (atomOwner ⟨5852,by decide⟩) 129 (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5852_valid endpointValue5853_valid endpointPass5852_10
theorem atomReplay5852 : Numerics.SpanFeatureBounds (atomOwner ⟨5852,by decide⟩) (atomSpan ⟨5852,by decide⟩) (atomLeft ⟨5852,by decide⟩) (atomRight ⟨5852,by decide⟩) := by
  have hs : atomSpan ⟨5852,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5852,by decide⟩ = (⟨5869416967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5852,by decide⟩ = (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5852_0_0j0
  · exact n5852_0_0j1
  · exact n5852_0_0j2
  · exact n5852_0_0j3
  · exact n5852_0_0j4
  · exact n5852_0_0j5
  · exact n5852_0_0j6
  · exact n5852_0_0j7
  · exact n5852_0_0j8
  · exact n5852_0_0j9
  · exact n5852_0_0j10
private theorem n5853_0_0j0 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t0
private theorem n5853_0_0j1 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t1
private theorem n5853_0_0j2 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t2
private theorem n5853_0_0j3 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t3
private theorem n5853_0_0j5 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t5
private theorem n5853_0_0j6 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5853_0_0v (fun _ => activeSpan129) n5853_0_0t6
private theorem n5853_0_0j7 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t7
private theorem n5853_0_0j8 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t8
private theorem n5853_0_0j9 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5853_0_0v (by simp) n5853_0_0t9
private theorem n5853_0_0j4 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5853_valid endpointValue5854_valid endpointPass5853_4
private theorem n5853_0_0j10 : SpanFeatureComponent (atomOwner ⟨5853,by decide⟩) 129 (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) (⟨217392303,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5853_valid endpointValue5854_valid endpointPass5853_10
theorem atomReplay5853 : Numerics.SpanFeatureBounds (atomOwner ⟨5853,by decide⟩) (atomSpan ⟨5853,by decide⟩) (atomLeft ⟨5853,by decide⟩) (atomRight ⟨5853,by decide⟩) := by
  have hs : atomSpan ⟨5853,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5853,by decide⟩ = (⟨3668440373,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5853,by decide⟩ = (⟨217392303,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5853_0_0j0
  · exact n5853_0_0j1
  · exact n5853_0_0j2
  · exact n5853_0_0j3
  · exact n5853_0_0j4
  · exact n5853_0_0j5
  · exact n5853_0_0j6
  · exact n5853_0_0j7
  · exact n5853_0_0j8
  · exact n5853_0_0j9
  · exact n5853_0_0j10
private theorem n5854_0_0j0 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t0
private theorem n5854_0_0j1 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t1
private theorem n5854_0_0j2 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t2
private theorem n5854_0_0j3 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t3
private theorem n5854_0_0j5 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t5
private theorem n5854_0_0j6 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5854_0_0v (fun _ => activeSpan129) n5854_0_0t6
private theorem n5854_0_0j7 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t7
private theorem n5854_0_0j8 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t8
private theorem n5854_0_0j9 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5854_0_0v (by simp) n5854_0_0t9
private theorem n5854_0_0j4 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5854_valid endpointValue5855_valid endpointPass5854_4
private theorem n5854_0_0j10 : SpanFeatureComponent (atomOwner ⟨5854,by decide⟩) 129 (⟨217392303,335544320,by decide,by decide⟩ : ℚ) (⟨57321091,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5854_valid endpointValue5855_valid endpointPass5854_10
theorem atomReplay5854 : Numerics.SpanFeatureBounds (atomOwner ⟨5854,by decide⟩) (atomSpan ⟨5854,by decide⟩) (atomLeft ⟨5854,by decide⟩) (atomRight ⟨5854,by decide⟩) := by
  have hs : atomSpan ⟨5854,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5854,by decide⟩ = (⟨217392303,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5854,by decide⟩ = (⟨57321091,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5854_0_0j0
  · exact n5854_0_0j1
  · exact n5854_0_0j2
  · exact n5854_0_0j3
  · exact n5854_0_0j4
  · exact n5854_0_0j5
  · exact n5854_0_0j6
  · exact n5854_0_0j7
  · exact n5854_0_0j8
  · exact n5854_0_0j9
  · exact n5854_0_0j10
private theorem n5855_0_0j0 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t0
private theorem n5855_0_0j1 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t1
private theorem n5855_0_0j2 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t2
private theorem n5855_0_0j3 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t3
private theorem n5855_0_0j5 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t5
private theorem n5855_0_0j6 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5855_0_0v (fun _ => activeSpan129) n5855_0_0t6
private theorem n5855_0_0j7 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t7
private theorem n5855_0_0j8 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t8
private theorem n5855_0_0j9 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5855_0_0v (by simp) n5855_0_0t9
private theorem n5855_0_0j4 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5855_valid endpointValue5856_valid endpointPass5855_4
private theorem n5855_0_0j10 : SpanFeatureComponent (atomOwner ⟨5855,by decide⟩) 129 (⟨57321091,88473600,by decide,by decide⟩ : ℚ) (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5855_valid endpointValue5856_valid endpointPass5855_10
theorem atomReplay5855 : Numerics.SpanFeatureBounds (atomOwner ⟨5855,by decide⟩) (atomSpan ⟨5855,by decide⟩) (atomLeft ⟨5855,by decide⟩) (atomRight ⟨5855,by decide⟩) := by
  have hs : atomSpan ⟨5855,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5855,by decide⟩ = (⟨57321091,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5855,by decide⟩ = (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5855_0_0j0
  · exact n5855_0_0j1
  · exact n5855_0_0j2
  · exact n5855_0_0j3
  · exact n5855_0_0j4
  · exact n5855_0_0j5
  · exact n5855_0_0j6
  · exact n5855_0_0j7
  · exact n5855_0_0j8
  · exact n5855_0_0j9
  · exact n5855_0_0j10

theorem replayPart182 : CoversIndices AtomReplayed 5824 5856 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5824 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5824
  · intro h
    exact atomReplay5825
  · intro h
    exact atomReplay5826
  · intro h
    exact atomReplay5827
  · intro h
    exact atomReplay5828
  · intro h
    exact atomReplay5829
  · intro h
    exact atomReplay5830
  · intro h
    exact atomReplay5831
  · intro h
    exact atomReplay5832
  · intro h
    exact atomReplay5833
  · intro h
    exact atomReplay5834
  · intro h
    exact atomReplay5835
  · intro h
    exact atomReplay5836
  · intro h
    exact atomReplay5837
  · intro h
    exact atomReplay5838
  · intro h
    exact atomReplay5839
  · intro h
    exact atomReplay5840
  · intro h
    exact atomReplay5841
  · intro h
    exact atomReplay5842
  · intro h
    exact atomReplay5843
  · intro h
    exact atomReplay5844
  · intro h
    exact atomReplay5845
  · intro h
    exact atomReplay5846
  · intro h
    exact atomReplay5847
  · intro h
    exact atomReplay5848
  · intro h
    exact atomReplay5849
  · intro h
    exact atomReplay5850
  · intro h
    exact atomReplay5851
  · intro h
    exact atomReplay5852
  · intro h
    exact atomReplay5853
  · intro h
    exact atomReplay5854
  · intro h
    exact atomReplay5855
end Frankl.CertificateFeature
