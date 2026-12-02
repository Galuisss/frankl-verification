import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part187
import Frankl.CertificateFeatureReplay.Part185
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5984_0_0j0 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t0
private theorem n5984_0_0j1 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t1
private theorem n5984_0_0j2 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t2
private theorem n5984_0_0j3 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t3
private theorem n5984_0_0j5 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t5
private theorem n5984_0_0j6 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5984_0_0v (fun _ => activeSpan129) n5984_0_0t6
private theorem n5984_0_0j7 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t7
private theorem n5984_0_0j8 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t8
private theorem n5984_0_0j9 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5984_0_0v (by simp) n5984_0_0t9
private theorem n5984_0_0j4 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5984_valid endpointValue5985_valid endpointPass5984_4
private theorem n5984_0_0j10 : SpanFeatureComponent (atomOwner ⟨5984,by decide⟩) 129 (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5984_valid endpointValue5985_valid endpointPass5984_10
theorem atomReplay5984 : Numerics.SpanFeatureBounds (atomOwner ⟨5984,by decide⟩) (atomSpan ⟨5984,by decide⟩) (atomLeft ⟨5984,by decide⟩) (atomRight ⟨5984,by decide⟩) := by
  have hs : atomSpan ⟨5984,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5984,by decide⟩ = (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5984,by decide⟩ = (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5984_0_0j0
  · exact n5984_0_0j1
  · exact n5984_0_0j2
  · exact n5984_0_0j3
  · exact n5984_0_0j4
  · exact n5984_0_0j5
  · exact n5984_0_0j6
  · exact n5984_0_0j7
  · exact n5984_0_0j8
  · exact n5984_0_0j9
  · exact n5984_0_0j10
private theorem n5985_0_0j0 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t0
private theorem n5985_0_0j1 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t1
private theorem n5985_0_0j2 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t2
private theorem n5985_0_0j3 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t3
private theorem n5985_0_0j5 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t5
private theorem n5985_0_0j6 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5985_0_0v (fun _ => activeSpan129) n5985_0_0t6
private theorem n5985_0_0j7 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t7
private theorem n5985_0_0j8 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t8
private theorem n5985_0_0j9 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5985_0_0v (by simp) n5985_0_0t9
private theorem n5985_0_0j4 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5985_valid endpointValue5986_valid endpointPass5985_4
private theorem n5985_0_0j10 : SpanFeatureComponent (atomOwner ⟨5985,by decide⟩) 129 (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5985_valid endpointValue5986_valid endpointPass5985_10
theorem atomReplay5985 : Numerics.SpanFeatureBounds (atomOwner ⟨5985,by decide⟩) (atomSpan ⟨5985,by decide⟩) (atomLeft ⟨5985,by decide⟩) (atomRight ⟨5985,by decide⟩) := by
  have hs : atomSpan ⟨5985,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5985,by decide⟩ = (⟨3675132179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5985,by decide⟩ = (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5985_0_0j0
  · exact n5985_0_0j1
  · exact n5985_0_0j2
  · exact n5985_0_0j3
  · exact n5985_0_0j4
  · exact n5985_0_0j5
  · exact n5985_0_0j6
  · exact n5985_0_0j7
  · exact n5985_0_0j8
  · exact n5985_0_0j9
  · exact n5985_0_0j10
private theorem n5986_0_0j0 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t0
private theorem n5986_0_0j1 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t1
private theorem n5986_0_0j2 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t2
private theorem n5986_0_0j3 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t3
private theorem n5986_0_0j5 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t5
private theorem n5986_0_0j6 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5986_0_0v (fun _ => activeSpan129) n5986_0_0t6
private theorem n5986_0_0j7 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t7
private theorem n5986_0_0j8 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t8
private theorem n5986_0_0j9 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5986_0_0v (by simp) n5986_0_0t9
private theorem n5986_0_0j4 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5986_valid endpointValue5987_valid endpointPass5986_4
private theorem n5986_0_0j10 : SpanFeatureComponent (atomOwner ⟨5986,by decide⟩) 129 (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) (⟨91880521,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5986_valid endpointValue5987_valid endpointPass5986_10
theorem atomReplay5986 : Numerics.SpanFeatureBounds (atomOwner ⟨5986,by decide⟩) (atomSpan ⟨5986,by decide⟩) (atomLeft ⟨5986,by decide⟩) (atomRight ⟨5986,by decide⟩) := by
  have hs : atomSpan ⟨5986,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5986,by decide⟩ = (⟨1088941207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5986,by decide⟩ = (⟨91880521,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5986_0_0j0
  · exact n5986_0_0j1
  · exact n5986_0_0j2
  · exact n5986_0_0j3
  · exact n5986_0_0j4
  · exact n5986_0_0j5
  · exact n5986_0_0j6
  · exact n5986_0_0j7
  · exact n5986_0_0j8
  · exact n5986_0_0j9
  · exact n5986_0_0j10
private theorem n5987_0_0j0 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t0
private theorem n5987_0_0j1 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t1
private theorem n5987_0_0j2 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t2
private theorem n5987_0_0j3 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t3
private theorem n5987_0_0j5 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t5
private theorem n5987_0_0j6 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5987_0_0v (fun _ => activeSpan129) n5987_0_0t6
private theorem n5987_0_0j7 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t7
private theorem n5987_0_0j8 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t8
private theorem n5987_0_0j9 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5987_0_0v (by simp) n5987_0_0t9
private theorem n5987_0_0j4 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5987_valid endpointValue5988_valid endpointPass5987_4
private theorem n5987_0_0j10 : SpanFeatureComponent (atomOwner ⟨5987,by decide⟩) 129 (⟨91880521,141557760,by decide,by decide⟩ : ℚ) (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5987_valid endpointValue5988_valid endpointPass5987_10
theorem atomReplay5987 : Numerics.SpanFeatureBounds (atomOwner ⟨5987,by decide⟩) (atomSpan ⟨5987,by decide⟩) (atomLeft ⟨5987,by decide⟩) (atomRight ⟨5987,by decide⟩) := by
  have hs : atomSpan ⟨5987,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5987,by decide⟩ = (⟨91880521,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5987,by decide⟩ = (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5987_0_0j0
  · exact n5987_0_0j1
  · exact n5987_0_0j2
  · exact n5987_0_0j3
  · exact n5987_0_0j4
  · exact n5987_0_0j5
  · exact n5987_0_0j6
  · exact n5987_0_0j7
  · exact n5987_0_0j8
  · exact n5987_0_0j9
  · exact n5987_0_0j10
private theorem n5988_0_0j0 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t0
private theorem n5988_0_0j1 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t1
private theorem n5988_0_0j2 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t2
private theorem n5988_0_0j3 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t3
private theorem n5988_0_0j5 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t5
private theorem n5988_0_0j6 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5988_0_0v (fun _ => activeSpan129) n5988_0_0t6
private theorem n5988_0_0j7 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t7
private theorem n5988_0_0j8 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t8
private theorem n5988_0_0j9 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5988_0_0v (by simp) n5988_0_0t9
private theorem n5988_0_0j4 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5988_valid endpointValue5989_valid endpointPass5988_4
private theorem n5988_0_0j10 : SpanFeatureComponent (atomOwner ⟨5988,by decide⟩) 129 (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) (⟨27224511,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5988_valid endpointValue5989_valid endpointPass5988_10
theorem atomReplay5988 : Numerics.SpanFeatureBounds (atomOwner ⟨5988,by decide⟩) (atomSpan ⟨5988,by decide⟩) (atomLeft ⟨5988,by decide⟩) (atomRight ⟨5988,by decide⟩) := by
  have hs : atomSpan ⟨5988,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5988,by decide⟩ = (⟨29402119819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5988,by decide⟩ = (⟨27224511,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5988_0_0j0
  · exact n5988_0_0j1
  · exact n5988_0_0j2
  · exact n5988_0_0j3
  · exact n5988_0_0j4
  · exact n5988_0_0j5
  · exact n5988_0_0j6
  · exact n5988_0_0j7
  · exact n5988_0_0j8
  · exact n5988_0_0j9
  · exact n5988_0_0j10
private theorem n5989_0_0j0 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t0
private theorem n5989_0_0j1 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t1
private theorem n5989_0_0j2 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t2
private theorem n5989_0_0j3 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t3
private theorem n5989_0_0j5 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t5
private theorem n5989_0_0j6 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5989_0_0v (fun _ => activeSpan129) n5989_0_0t6
private theorem n5989_0_0j7 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t7
private theorem n5989_0_0j8 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t8
private theorem n5989_0_0j9 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5989_0_0v (by simp) n5989_0_0t9
private theorem n5989_0_0j4 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5989_valid endpointValue5990_valid endpointPass5989_4
private theorem n5989_0_0j10 : SpanFeatureComponent (atomOwner ⟨5989,by decide⟩) 129 (⟨27224511,41943040,by decide,by decide⟩ : ℚ) (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5989_valid endpointValue5990_valid endpointPass5989_10
theorem atomReplay5989 : Numerics.SpanFeatureBounds (atomOwner ⟨5989,by decide⟩) (atomSpan ⟨5989,by decide⟩) (atomLeft ⟨5989,by decide⟩) (atomRight ⟨5989,by decide⟩) := by
  have hs : atomSpan ⟨5989,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5989,by decide⟩ = (⟨27224511,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5989,by decide⟩ = (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5989_0_0j0
  · exact n5989_0_0j1
  · exact n5989_0_0j2
  · exact n5989_0_0j3
  · exact n5989_0_0j4
  · exact n5989_0_0j5
  · exact n5989_0_0j6
  · exact n5989_0_0j7
  · exact n5989_0_0j8
  · exact n5989_0_0j9
  · exact n5989_0_0j10
private theorem n5990_0_0j0 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t0
private theorem n5990_0_0j1 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t1
private theorem n5990_0_0j2 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t2
private theorem n5990_0_0j3 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t3
private theorem n5990_0_0j5 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t5
private theorem n5990_0_0j6 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5990_0_0v (fun _ => activeSpan129) n5990_0_0t6
private theorem n5990_0_0j7 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t7
private theorem n5990_0_0j8 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t8
private theorem n5990_0_0j9 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5990_0_0v (by simp) n5990_0_0t9
private theorem n5990_0_0j4 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5990_valid endpointValue5991_valid endpointPass5990_4
private theorem n5990_0_0j10 : SpanFeatureComponent (atomOwner ⟨5990,by decide⟩) 129 (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) (⟨7178509,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5990_valid endpointValue5991_valid endpointPass5990_10
theorem atomReplay5990 : Numerics.SpanFeatureBounds (atomOwner ⟨5990,by decide⟩) (atomSpan ⟨5990,by decide⟩) (atomLeft ⟨5990,by decide⟩) (atomRight ⟨5990,by decide⟩) := by
  have hs : atomSpan ⟨5990,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5990,by decide⟩ = (⟨29402822897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5990,by decide⟩ = (⟨7178509,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5990_0_0j0
  · exact n5990_0_0j1
  · exact n5990_0_0j2
  · exact n5990_0_0j3
  · exact n5990_0_0j4
  · exact n5990_0_0j5
  · exact n5990_0_0j6
  · exact n5990_0_0j7
  · exact n5990_0_0j8
  · exact n5990_0_0j9
  · exact n5990_0_0j10
private theorem n5991_0_0j0 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t0
private theorem n5991_0_0j1 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t1
private theorem n5991_0_0j2 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t2
private theorem n5991_0_0j3 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t3
private theorem n5991_0_0j5 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t5
private theorem n5991_0_0j6 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5991_0_0v (fun _ => activeSpan129) n5991_0_0t6
private theorem n5991_0_0j7 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t7
private theorem n5991_0_0j8 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t8
private theorem n5991_0_0j9 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5991_0_0v (by simp) n5991_0_0t9
private theorem n5991_0_0j4 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5991_valid endpointValue5992_valid endpointPass5991_4
private theorem n5991_0_0j10 : SpanFeatureComponent (atomOwner ⟨5991,by decide⟩) 129 (⟨7178509,11059200,by decide,by decide⟩ : ℚ) (⟨43560773,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5991_valid endpointValue5992_valid endpointPass5991_10
theorem atomReplay5991 : Numerics.SpanFeatureBounds (atomOwner ⟨5991,by decide⟩) (atomSpan ⟨5991,by decide⟩) (atomLeft ⟨5991,by decide⟩) (atomRight ⟨5991,by decide⟩) := by
  have hs : atomSpan ⟨5991,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5991,by decide⟩ = (⟨7178509,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5991,by decide⟩ = (⟨43560773,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5991_0_0j0
  · exact n5991_0_0j1
  · exact n5991_0_0j2
  · exact n5991_0_0j3
  · exact n5991_0_0j4
  · exact n5991_0_0j5
  · exact n5991_0_0j6
  · exact n5991_0_0j7
  · exact n5991_0_0j8
  · exact n5991_0_0j9
  · exact n5991_0_0j10
private theorem n5992_0_0j0 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t0
private theorem n5992_0_0j1 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t1
private theorem n5992_0_0j2 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t2
private theorem n5992_0_0j3 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t3
private theorem n5992_0_0j5 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t5
private theorem n5992_0_0j6 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5992_0_0v (fun _ => activeSpan129) n5992_0_0t6
private theorem n5992_0_0j7 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t7
private theorem n5992_0_0j8 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t8
private theorem n5992_0_0j9 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5992_0_0v (by simp) n5992_0_0t9
private theorem n5992_0_0j4 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5992_valid endpointValue5993_valid endpointPass5992_4
private theorem n5992_0_0j10 : SpanFeatureComponent (atomOwner ⟨5992,by decide⟩) 129 (⟨43560773,67108864,by decide,by decide⟩ : ℚ) (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5992_valid endpointValue5993_valid endpointPass5992_10
theorem atomReplay5992 : Numerics.SpanFeatureBounds (atomOwner ⟨5992,by decide⟩) (atomSpan ⟨5992,by decide⟩) (atomLeft ⟨5992,by decide⟩) (atomRight ⟨5992,by decide⟩) := by
  have hs : atomSpan ⟨5992,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5992,by decide⟩ = (⟨43560773,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5992,by decide⟩ = (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5992_0_0j0
  · exact n5992_0_0j1
  · exact n5992_0_0j2
  · exact n5992_0_0j3
  · exact n5992_0_0j4
  · exact n5992_0_0j5
  · exact n5992_0_0j6
  · exact n5992_0_0j7
  · exact n5992_0_0j8
  · exact n5992_0_0j9
  · exact n5992_0_0j10
private theorem n5993_0_0j0 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t0
private theorem n5993_0_0j1 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t1
private theorem n5993_0_0j2 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t2
private theorem n5993_0_0j3 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t3
private theorem n5993_0_0j5 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t5
private theorem n5993_0_0j6 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5993_0_0v (fun _ => activeSpan129) n5993_0_0t6
private theorem n5993_0_0j7 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t7
private theorem n5993_0_0j8 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t8
private theorem n5993_0_0j9 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5993_0_0v (by simp) n5993_0_0t9
private theorem n5993_0_0j4 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5993_valid endpointValue5994_valid endpointPass5993_4
private theorem n5993_0_0j10 : SpanFeatureComponent (atomOwner ⟨5993,by decide⟩) 129 (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5993_valid endpointValue5994_valid endpointPass5993_10
theorem atomReplay5993 : Numerics.SpanFeatureBounds (atomOwner ⟨5993,by decide⟩) (atomSpan ⟨5993,by decide⟩) (atomLeft ⟨5993,by decide⟩) (atomRight ⟨5993,by decide⟩) := by
  have hs : atomSpan ⟨5993,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5993,by decide⟩ = (⟨3675483703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5993,by decide⟩ = (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5993_0_0j0
  · exact n5993_0_0j1
  · exact n5993_0_0j2
  · exact n5993_0_0j3
  · exact n5993_0_0j4
  · exact n5993_0_0j5
  · exact n5993_0_0j6
  · exact n5993_0_0j7
  · exact n5993_0_0j8
  · exact n5993_0_0j9
  · exact n5993_0_0j10
private theorem n5994_0_0j0 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t0
private theorem n5994_0_0j1 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t1
private theorem n5994_0_0j2 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t2
private theorem n5994_0_0j3 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t3
private theorem n5994_0_0j5 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t5
private theorem n5994_0_0j6 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5994_0_0v (fun _ => activeSpan129) n5994_0_0t6
private theorem n5994_0_0j7 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t7
private theorem n5994_0_0j8 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t8
private theorem n5994_0_0j9 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5994_0_0v (by simp) n5994_0_0t9
private theorem n5994_0_0j4 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5994_valid endpointValue5995_valid endpointPass5994_4
private theorem n5994_0_0j10 : SpanFeatureComponent (atomOwner ⟨5994,by decide⟩) 129 (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) (⟨17016529,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5994_valid endpointValue5995_valid endpointPass5994_10
theorem atomReplay5994 : Numerics.SpanFeatureBounds (atomOwner ⟨5994,by decide⟩) (atomSpan ⟨5994,by decide⟩) (atomLeft ⟨5994,by decide⟩) (atomRight ⟨5994,by decide⟩) := by
  have hs : atomSpan ⟨5994,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5994,by decide⟩ = (⟨5880843281,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5994,by decide⟩ = (⟨17016529,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5994_0_0j0
  · exact n5994_0_0j1
  · exact n5994_0_0j2
  · exact n5994_0_0j3
  · exact n5994_0_0j4
  · exact n5994_0_0j5
  · exact n5994_0_0j6
  · exact n5994_0_0j7
  · exact n5994_0_0j8
  · exact n5994_0_0j9
  · exact n5994_0_0j10
private theorem n5995_0_0j0 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t0
private theorem n5995_0_0j1 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t1
private theorem n5995_0_0j2 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t2
private theorem n5995_0_0j3 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t3
private theorem n5995_0_0j5 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t5
private theorem n5995_0_0j6 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5995_0_0v (fun _ => activeSpan129) n5995_0_0t6
private theorem n5995_0_0j7 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t7
private theorem n5995_0_0j8 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t8
private theorem n5995_0_0j9 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5995_0_0v (by simp) n5995_0_0t9
private theorem n5995_0_0j4 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5995_valid endpointValue5996_valid endpointPass5995_4
private theorem n5995_0_0j10 : SpanFeatureComponent (atomOwner ⟨5995,by decide⟩) 129 (⟨17016529,26214400,by decide,by decide⟩ : ℚ) (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5995_valid endpointValue5996_valid endpointPass5995_10
theorem atomReplay5995 : Numerics.SpanFeatureBounds (atomOwner ⟨5995,by decide⟩) (atomSpan ⟨5995,by decide⟩) (atomLeft ⟨5995,by decide⟩) (atomRight ⟨5995,by decide⟩) := by
  have hs : atomSpan ⟨5995,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5995,by decide⟩ = (⟨17016529,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5995,by decide⟩ = (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5995_0_0j0
  · exact n5995_0_0j1
  · exact n5995_0_0j2
  · exact n5995_0_0j3
  · exact n5995_0_0j4
  · exact n5995_0_0j5
  · exact n5995_0_0j6
  · exact n5995_0_0j7
  · exact n5995_0_0j8
  · exact n5995_0_0j9
  · exact n5995_0_0j10
private theorem n5996_0_0j0 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t0
private theorem n5996_0_0j1 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t1
private theorem n5996_0_0j2 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t2
private theorem n5996_0_0j3 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t3
private theorem n5996_0_0j5 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t5
private theorem n5996_0_0j6 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5996_0_0v (fun _ => activeSpan129) n5996_0_0t6
private theorem n5996_0_0j7 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t7
private theorem n5996_0_0j8 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t8
private theorem n5996_0_0j9 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5996_0_0v (by simp) n5996_0_0t9
private theorem n5996_0_0j4 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5996_valid endpointValue5997_valid endpointPass5996_4
private theorem n5996_0_0j10 : SpanFeatureComponent (atomOwner ⟨5996,by decide⟩) 129 (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5996_valid endpointValue5997_valid endpointPass5996_10
theorem atomReplay5996 : Numerics.SpanFeatureBounds (atomOwner ⟨5996,by decide⟩) (atomSpan ⟨5996,by decide⟩) (atomLeft ⟨5996,by decide⟩) (atomRight ⟨5996,by decide⟩) := by
  have hs : atomSpan ⟨5996,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5996,by decide⟩ = (⟨29404906739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5996,by decide⟩ = (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5996_0_0j0
  · exact n5996_0_0j1
  · exact n5996_0_0j2
  · exact n5996_0_0j3
  · exact n5996_0_0j4
  · exact n5996_0_0j5
  · exact n5996_0_0j6
  · exact n5996_0_0j7
  · exact n5996_0_0j8
  · exact n5996_0_0j9
  · exact n5996_0_0j10
private theorem n5997_0_0j0 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t0
private theorem n5997_0_0j1 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t1
private theorem n5997_0_0j2 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t2
private theorem n5997_0_0j3 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t3
private theorem n5997_0_0j5 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t5
private theorem n5997_0_0j6 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5997_0_0v (fun _ => activeSpan129) n5997_0_0t6
private theorem n5997_0_0j7 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t7
private theorem n5997_0_0j8 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t8
private theorem n5997_0_0j9 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5997_0_0v (by simp) n5997_0_0t9
private theorem n5997_0_0j4 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5997_valid endpointValue5998_valid endpointPass5997_4
private theorem n5997_0_0j10 : SpanFeatureComponent (atomOwner ⟨5997,by decide⟩) 129 (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5997_valid endpointValue5998_valid endpointPass5997_10
theorem atomReplay5997 : Numerics.SpanFeatureBounds (atomOwner ⟨5997,by decide⟩) (atomSpan ⟨5997,by decide⟩) (atomLeft ⟨5997,by decide⟩) (atomRight ⟨5997,by decide⟩) := by
  have hs : atomSpan ⟨5997,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5997,by decide⟩ = (⟨735131257,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5997,by decide⟩ = (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5997_0_0j0
  · exact n5997_0_0j1
  · exact n5997_0_0j2
  · exact n5997_0_0j3
  · exact n5997_0_0j4
  · exact n5997_0_0j5
  · exact n5997_0_0j6
  · exact n5997_0_0j7
  · exact n5997_0_0j8
  · exact n5997_0_0j9
  · exact n5997_0_0j10
private theorem n5998_0_0j0 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t0
private theorem n5998_0_0j1 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t1
private theorem n5998_0_0j2 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t2
private theorem n5998_0_0j3 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t3
private theorem n5998_0_0j5 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t5
private theorem n5998_0_0j6 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5998_0_0v (fun _ => activeSpan129) n5998_0_0t6
private theorem n5998_0_0j7 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t7
private theorem n5998_0_0j8 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t8
private theorem n5998_0_0j9 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5998_0_0v (by simp) n5998_0_0t9
private theorem n5998_0_0j4 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5998_valid endpointValue5999_valid endpointPass5998_4
private theorem n5998_0_0j10 : SpanFeatureComponent (atomOwner ⟨5998,by decide⟩) 129 (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) (⟨11486693,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5998_valid endpointValue5999_valid endpointPass5998_10
theorem atomReplay5998 : Numerics.SpanFeatureBounds (atomOwner ⟨5998,by decide⟩) (atomSpan ⟨5998,by decide⟩) (atomLeft ⟨5998,by decide⟩) (atomRight ⟨5998,by decide⟩) := by
  have hs : atomSpan ⟨5998,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5998,by decide⟩ = (⟨1089096027,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5998,by decide⟩ = (⟨11486693,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5998_0_0j0
  · exact n5998_0_0j1
  · exact n5998_0_0j2
  · exact n5998_0_0j3
  · exact n5998_0_0j4
  · exact n5998_0_0j5
  · exact n5998_0_0j6
  · exact n5998_0_0j7
  · exact n5998_0_0j8
  · exact n5998_0_0j9
  · exact n5998_0_0j10
private theorem n5999_0_0j0 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t0
private theorem n5999_0_0j1 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t1
private theorem n5999_0_0j2 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t2
private theorem n5999_0_0j3 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t3
private theorem n5999_0_0j5 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t5
private theorem n5999_0_0j6 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5999_0_0v (fun _ => activeSpan129) n5999_0_0t6
private theorem n5999_0_0j7 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t7
private theorem n5999_0_0j8 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t8
private theorem n5999_0_0j9 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5999_0_0v (by simp) n5999_0_0t9
private theorem n5999_0_0j4 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5999_valid endpointValue6000_valid endpointPass5999_4
private theorem n5999_0_0j10 : SpanFeatureComponent (atomOwner ⟨5999,by decide⟩) 129 (⟨11486693,17694720,by decide,by decide⟩ : ℚ) (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5999_valid endpointValue6000_valid endpointPass5999_10
theorem atomReplay5999 : Numerics.SpanFeatureBounds (atomOwner ⟨5999,by decide⟩) (atomSpan ⟨5999,by decide⟩) (atomLeft ⟨5999,by decide⟩) (atomRight ⟨5999,by decide⟩) := by
  have hs : atomSpan ⟨5999,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5999,by decide⟩ = (⟨11486693,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5999,by decide⟩ = (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5999_0_0j0
  · exact n5999_0_0j1
  · exact n5999_0_0j2
  · exact n5999_0_0j3
  · exact n5999_0_0j4
  · exact n5999_0_0j5
  · exact n5999_0_0j6
  · exact n5999_0_0j7
  · exact n5999_0_0j8
  · exact n5999_0_0j9
  · exact n5999_0_0j10
private theorem n6000_0_0j0 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t0
private theorem n6000_0_0j1 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t1
private theorem n6000_0_0j2 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t2
private theorem n6000_0_0j3 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t3
private theorem n6000_0_0j5 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t5
private theorem n6000_0_0j6 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6000_0_0v (fun _ => activeSpan129) n6000_0_0t6
private theorem n6000_0_0j7 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t7
private theorem n6000_0_0j8 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t8
private theorem n6000_0_0j9 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6000_0_0v (by simp) n6000_0_0t9
private theorem n6000_0_0j4 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6000_valid endpointValue6001_valid endpointPass6000_4
private theorem n6000_0_0j10 : SpanFeatureComponent (atomOwner ⟨6000,by decide⟩) 129 (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) (⟨136141729,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6000_valid endpointValue6001_valid endpointPass6000_10
theorem atomReplay6000 : Numerics.SpanFeatureBounds (atomOwner ⟨6000,by decide⟩) (atomSpan ⟨6000,by decide⟩) (atomLeft ⟨6000,by decide⟩) (atomRight ⟨6000,by decide⟩) := by
  have hs : atomSpan ⟨6000,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6000,by decide⟩ = (⟨29406274327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6000,by decide⟩ = (⟨136141729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6000_0_0j0
  · exact n6000_0_0j1
  · exact n6000_0_0j2
  · exact n6000_0_0j3
  · exact n6000_0_0j4
  · exact n6000_0_0j5
  · exact n6000_0_0j6
  · exact n6000_0_0j7
  · exact n6000_0_0j8
  · exact n6000_0_0j9
  · exact n6000_0_0j10
private theorem n6001_0_0j0 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t0
private theorem n6001_0_0j1 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t1
private theorem n6001_0_0j2 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t2
private theorem n6001_0_0j3 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t3
private theorem n6001_0_0j5 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t5
private theorem n6001_0_0j6 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6001_0_0v (fun _ => activeSpan129) n6001_0_0t6
private theorem n6001_0_0j7 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t7
private theorem n6001_0_0j8 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t8
private theorem n6001_0_0j9 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6001_0_0v (by simp) n6001_0_0t9
private theorem n6001_0_0j4 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6001_valid endpointValue6002_valid endpointPass6001_4
private theorem n6001_0_0j10 : SpanFeatureComponent (atomOwner ⟨6001,by decide⟩) 129 (⟨136141729,209715200,by decide,by decide⟩ : ℚ) (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6001_valid endpointValue6002_valid endpointPass6001_10
theorem atomReplay6001 : Numerics.SpanFeatureBounds (atomOwner ⟨6001,by decide⟩) (atomSpan ⟨6001,by decide⟩) (atomLeft ⟨6001,by decide⟩) (atomRight ⟨6001,by decide⟩) := by
  have hs : atomSpan ⟨6001,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6001,by decide⟩ = (⟨136141729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6001,by decide⟩ = (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6001_0_0j0
  · exact n6001_0_0j1
  · exact n6001_0_0j2
  · exact n6001_0_0j3
  · exact n6001_0_0j4
  · exact n6001_0_0j5
  · exact n6001_0_0j6
  · exact n6001_0_0j7
  · exact n6001_0_0j8
  · exact n6001_0_0j9
  · exact n6001_0_0j10
private theorem n6002_0_0j0 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t0
private theorem n6002_0_0j1 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t1
private theorem n6002_0_0j2 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t2
private theorem n6002_0_0j3 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t3
private theorem n6002_0_0j5 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t5
private theorem n6002_0_0j6 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6002_0_0v (fun _ => activeSpan129) n6002_0_0t6
private theorem n6002_0_0j7 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t7
private theorem n6002_0_0j8 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t8
private theorem n6002_0_0j9 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6002_0_0v (by simp) n6002_0_0t9
private theorem n6002_0_0j4 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6002_valid endpointValue6003_valid endpointPass6002_4
private theorem n6002_0_0j10 : SpanFeatureComponent (atomOwner ⟨6002,by decide⟩) 129 (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) (⟨459488881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6002_valid endpointValue6003_valid endpointPass6002_10
theorem atomReplay6002 : Numerics.SpanFeatureBounds (atomOwner ⟨6002,by decide⟩) (atomSpan ⟨6002,by decide⟩) (atomLeft ⟨6002,by decide⟩) (atomRight ⟨6002,by decide⟩) := by
  have hs : atomSpan ⟨6002,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6002,by decide⟩ = (⟨5881390297,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6002,by decide⟩ = (⟨459488881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6002_0_0j0
  · exact n6002_0_0j1
  · exact n6002_0_0j2
  · exact n6002_0_0j3
  · exact n6002_0_0j4
  · exact n6002_0_0j5
  · exact n6002_0_0j6
  · exact n6002_0_0j7
  · exact n6002_0_0j8
  · exact n6002_0_0j9
  · exact n6002_0_0j10
private theorem n6003_0_0j0 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t0
private theorem n6003_0_0j1 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t1
private theorem n6003_0_0j2 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t2
private theorem n6003_0_0j3 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t3
private theorem n6003_0_0j5 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t5
private theorem n6003_0_0j6 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6003_0_0v (fun _ => activeSpan129) n6003_0_0t6
private theorem n6003_0_0j7 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t7
private theorem n6003_0_0j8 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t8
private theorem n6003_0_0j9 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6003_0_0v (by simp) n6003_0_0t9
private theorem n6003_0_0j4 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6003_valid endpointValue6004_valid endpointPass6003_4
private theorem n6003_0_0j10 : SpanFeatureComponent (atomOwner ⟨6003,by decide⟩) 129 (⟨459488881,707788800,by decide,by decide⟩ : ℚ) (⟨217834253,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6003_valid endpointValue6004_valid endpointPass6003_10
theorem atomReplay6003 : Numerics.SpanFeatureBounds (atomOwner ⟨6003,by decide⟩) (atomSpan ⟨6003,by decide⟩) (atomLeft ⟨6003,by decide⟩) (atomRight ⟨6003,by decide⟩) := by
  have hs : atomSpan ⟨6003,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6003,by decide⟩ = (⟨459488881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6003,by decide⟩ = (⟨217834253,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6003_0_0j0
  · exact n6003_0_0j1
  · exact n6003_0_0j2
  · exact n6003_0_0j3
  · exact n6003_0_0j4
  · exact n6003_0_0j5
  · exact n6003_0_0j6
  · exact n6003_0_0j7
  · exact n6003_0_0j8
  · exact n6003_0_0j9
  · exact n6003_0_0j10
private theorem n6004_0_0j0 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t0
private theorem n6004_0_0j1 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t1
private theorem n6004_0_0j2 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t2
private theorem n6004_0_0j3 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t3
private theorem n6004_0_0j5 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t5
private theorem n6004_0_0j6 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6004_0_0v (fun _ => activeSpan129) n6004_0_0t6
private theorem n6004_0_0j7 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t7
private theorem n6004_0_0j8 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t8
private theorem n6004_0_0j9 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6004_0_0v (by simp) n6004_0_0t9
private theorem n6004_0_0j4 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6004_valid endpointValue6005_valid endpointPass6004_4
private theorem n6004_0_0j10 : SpanFeatureComponent (atomOwner ⟨6004,by decide⟩) 129 (⟨217834253,335544320,by decide,by decide⟩ : ℚ) (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6004_valid endpointValue6005_valid endpointPass6004_10
theorem atomReplay6004 : Numerics.SpanFeatureBounds (atomOwner ⟨6004,by decide⟩) (atomSpan ⟨6004,by decide⟩) (atomLeft ⟨6004,by decide⟩) (atomRight ⟨6004,by decide⟩) := by
  have hs : atomSpan ⟨6004,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6004,by decide⟩ = (⟨217834253,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6004,by decide⟩ = (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6004_0_0j0
  · exact n6004_0_0j1
  · exact n6004_0_0j2
  · exact n6004_0_0j3
  · exact n6004_0_0j4
  · exact n6004_0_0j5
  · exact n6004_0_0j6
  · exact n6004_0_0j7
  · exact n6004_0_0j8
  · exact n6004_0_0j9
  · exact n6004_0_0j10
private theorem n6005_0_0j0 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t0
private theorem n6005_0_0j1 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t1
private theorem n6005_0_0j2 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t2
private theorem n6005_0_0j3 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t3
private theorem n6005_0_0j5 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t5
private theorem n6005_0_0j6 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6005_0_0v (fun _ => activeSpan129) n6005_0_0t6
private theorem n6005_0_0j7 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t7
private theorem n6005_0_0j8 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t8
private theorem n6005_0_0j9 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6005_0_0v (by simp) n6005_0_0t9
private theorem n6005_0_0j4 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6005_valid endpointValue6006_valid endpointPass6005_4
private theorem n6005_0_0j10 : SpanFeatureComponent (atomOwner ⟨6005,by decide⟩) 129 (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6005_valid endpointValue6006_valid endpointPass6005_10
theorem atomReplay6005 : Numerics.SpanFeatureBounds (atomOwner ⟨6005,by decide⟩) (atomSpan ⟨6005,by decide⟩) (atomLeft ⟨6005,by decide⟩) (atomRight ⟨6005,by decide⟩) := by
  have hs : atomSpan ⟨6005,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6005,by decide⟩ = (⟨3675994849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6005,by decide⟩ = (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6005_0_0j0
  · exact n6005_0_0j1
  · exact n6005_0_0j2
  · exact n6005_0_0j3
  · exact n6005_0_0j4
  · exact n6005_0_0j5
  · exact n6005_0_0j6
  · exact n6005_0_0j7
  · exact n6005_0_0j8
  · exact n6005_0_0j9
  · exact n6005_0_0j10
private theorem n6006_0_0j0 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t0
private theorem n6006_0_0j1 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t1
private theorem n6006_0_0j2 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t2
private theorem n6006_0_0j3 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t3
private theorem n6006_0_0j5 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t5
private theorem n6006_0_0j6 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6006_0_0v (fun _ => activeSpan129) n6006_0_0t6
private theorem n6006_0_0j7 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t7
private theorem n6006_0_0j8 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t8
private theorem n6006_0_0j9 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6006_0_0v (by simp) n6006_0_0t9
private theorem n6006_0_0j4 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6006_valid endpointValue6007_valid endpointPass6006_4
private theorem n6006_0_0j10 : SpanFeatureComponent (atomOwner ⟨6006,by decide⟩) 129 (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) (⟨831,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6006_valid endpointValue6007_valid endpointPass6006_10
theorem atomReplay6006 : Numerics.SpanFeatureBounds (atomOwner ⟨6006,by decide⟩) (atomSpan ⟨6006,by decide⟩) (atomLeft ⟨6006,by decide⟩) (atomRight ⟨6006,by decide⟩) := by
  have hs : atomSpan ⟨6006,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6006,by decide⟩ = (⟨29408292289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6006,by decide⟩ = (⟨831,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6006_0_0j0
  · exact n6006_0_0j1
  · exact n6006_0_0j2
  · exact n6006_0_0j3
  · exact n6006_0_0j4
  · exact n6006_0_0j5
  · exact n6006_0_0j6
  · exact n6006_0_0j7
  · exact n6006_0_0j8
  · exact n6006_0_0j9
  · exact n6006_0_0j10
private theorem n6007_0_0j0 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t0
private theorem n6007_0_0j1 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t1
private theorem n6007_0_0j2 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t2
private theorem n6007_0_0j3 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t3
private theorem n6007_0_0j5 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t5
private theorem n6007_0_0j6 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6007_0_0v (fun _ => activeSpan129) n6007_0_0t6
private theorem n6007_0_0j7 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t7
private theorem n6007_0_0j8 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t8
private theorem n6007_0_0j9 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6007_0_0v (by simp) n6007_0_0t9
private theorem n6007_0_0j4 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6007_valid endpointValue6008_valid endpointPass6007_4
private theorem n6007_0_0j10 : SpanFeatureComponent (atomOwner ⟨6007,by decide⟩) 129 (⟨831,1280,by decide,by decide⟩ : ℚ) (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6007_valid endpointValue6008_valid endpointPass6007_10
theorem atomReplay6007 : Numerics.SpanFeatureBounds (atomOwner ⟨6007,by decide⟩) (atomSpan ⟨6007,by decide⟩) (atomLeft ⟨6007,by decide⟩) (atomRight ⟨6007,by decide⟩) := by
  have hs : atomSpan ⟨6007,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6007,by decide⟩ = (⟨831,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6007,by decide⟩ = (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6007_0_0j0
  · exact n6007_0_0j1
  · exact n6007_0_0j2
  · exact n6007_0_0j3
  · exact n6007_0_0j4
  · exact n6007_0_0j5
  · exact n6007_0_0j6
  · exact n6007_0_0j7
  · exact n6007_0_0j8
  · exact n6007_0_0j9
  · exact n6007_0_0j10
private theorem n6008_0_0j0 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t0
private theorem n6008_0_0j1 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t1
private theorem n6008_0_0j2 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t2
private theorem n6008_0_0j3 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t3
private theorem n6008_0_0j5 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t5
private theorem n6008_0_0j6 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6008_0_0v (fun _ => activeSpan129) n6008_0_0t6
private theorem n6008_0_0j7 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t7
private theorem n6008_0_0j8 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t8
private theorem n6008_0_0j9 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6008_0_0v (by simp) n6008_0_0t9
private theorem n6008_0_0j4 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6008_valid endpointValue6009_valid endpointPass6008_4
private theorem n6008_0_0j10 : SpanFeatureComponent (atomOwner ⟨6008,by decide⟩) 129 (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6008_valid endpointValue6009_valid endpointPass6008_10
theorem atomReplay6008 : Numerics.SpanFeatureBounds (atomOwner ⟨6008,by decide⟩) (atomSpan ⟨6008,by decide⟩) (atomLeft ⟨6008,by decide⟩) (atomRight ⟨6008,by decide⟩) := by
  have hs : atomSpan ⟨6008,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6008,by decide⟩ = (⟨29408955839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6008,by decide⟩ = (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6008_0_0j0
  · exact n6008_0_0j1
  · exact n6008_0_0j2
  · exact n6008_0_0j3
  · exact n6008_0_0j4
  · exact n6008_0_0j5
  · exact n6008_0_0j6
  · exact n6008_0_0j7
  · exact n6008_0_0j8
  · exact n6008_0_0j9
  · exact n6008_0_0j10
private theorem n6009_0_0j0 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t0
private theorem n6009_0_0j1 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t1
private theorem n6009_0_0j2 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t2
private theorem n6009_0_0j3 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t3
private theorem n6009_0_0j5 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t5
private theorem n6009_0_0j6 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6009_0_0v (fun _ => activeSpan129) n6009_0_0t6
private theorem n6009_0_0j7 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t7
private theorem n6009_0_0j8 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t8
private theorem n6009_0_0j9 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6009_0_0v (by simp) n6009_0_0t9
private theorem n6009_0_0j4 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6009_valid endpointValue6010_valid endpointPass6009_4
private theorem n6009_0_0j10 : SpanFeatureComponent (atomOwner ⟨6009,by decide⟩) 129 (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6009_valid endpointValue6010_valid endpointPass6009_10
theorem atomReplay6009 : Numerics.SpanFeatureBounds (atomOwner ⟨6009,by decide⟩) (atomSpan ⟨6009,by decide⟩) (atomLeft ⟨6009,by decide⟩) (atomRight ⟨6009,by decide⟩) := by
  have hs : atomSpan ⟨6009,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6009,by decide⟩ = (⟨735232147,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6009,by decide⟩ = (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6009_0_0j0
  · exact n6009_0_0j1
  · exact n6009_0_0j2
  · exact n6009_0_0j3
  · exact n6009_0_0j4
  · exact n6009_0_0j5
  · exact n6009_0_0j6
  · exact n6009_0_0j7
  · exact n6009_0_0j8
  · exact n6009_0_0j9
  · exact n6009_0_0j10
private theorem n6010_0_0j0 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t0
private theorem n6010_0_0j1 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t1
private theorem n6010_0_0j2 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t2
private theorem n6010_0_0j3 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t3
private theorem n6010_0_0j5 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t5
private theorem n6010_0_0j6 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6010_0_0v (fun _ => activeSpan129) n6010_0_0t6
private theorem n6010_0_0j7 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t7
private theorem n6010_0_0j8 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t8
private theorem n6010_0_0j9 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6010_0_0v (by simp) n6010_0_0t9
private theorem n6010_0_0j4 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6010_valid endpointValue6011_valid endpointPass6010_4
private theorem n6010_0_0j10 : SpanFeatureComponent (atomOwner ⟨6010,by decide⟩) 129 (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) (⟨459530351,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6010_valid endpointValue6011_valid endpointPass6010_10
theorem atomReplay6010 : Numerics.SpanFeatureBounds (atomOwner ⟨6010,by decide⟩) (atomSpan ⟨6010,by decide⟩) (atomLeft ⟨6010,by decide⟩) (atomRight ⟨6010,by decide⟩) := by
  have hs : atomSpan ⟨6010,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6010,by decide⟩ = (⟨1089244991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6010,by decide⟩ = (⟨459530351,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6010_0_0j0
  · exact n6010_0_0j1
  · exact n6010_0_0j2
  · exact n6010_0_0j3
  · exact n6010_0_0j4
  · exact n6010_0_0j5
  · exact n6010_0_0j6
  · exact n6010_0_0j7
  · exact n6010_0_0j8
  · exact n6010_0_0j9
  · exact n6010_0_0j10
private theorem n6011_0_0j0 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t0
private theorem n6011_0_0j1 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t1
private theorem n6011_0_0j2 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t2
private theorem n6011_0_0j3 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t3
private theorem n6011_0_0j5 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t5
private theorem n6011_0_0j6 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6011_0_0v (fun _ => activeSpan129) n6011_0_0t6
private theorem n6011_0_0j7 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t7
private theorem n6011_0_0j8 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t8
private theorem n6011_0_0j9 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6011_0_0v (by simp) n6011_0_0t9
private theorem n6011_0_0j4 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6011_valid endpointValue6012_valid endpointPass6011_4
private theorem n6011_0_0j10 : SpanFeatureComponent (atomOwner ⟨6011,by decide⟩) 129 (⟨459530351,707788800,by decide,by decide⟩ : ℚ) (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6011_valid endpointValue6012_valid endpointPass6011_10
theorem atomReplay6011 : Numerics.SpanFeatureBounds (atomOwner ⟨6011,by decide⟩) (atomSpan ⟨6011,by decide⟩) (atomLeft ⟨6011,by decide⟩) (atomRight ⟨6011,by decide⟩) := by
  have hs : atomSpan ⟨6011,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6011,by decide⟩ = (⟨459530351,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6011,by decide⟩ = (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6011_0_0j0
  · exact n6011_0_0j1
  · exact n6011_0_0j2
  · exact n6011_0_0j3
  · exact n6011_0_0j4
  · exact n6011_0_0j5
  · exact n6011_0_0j6
  · exact n6011_0_0j7
  · exact n6011_0_0j8
  · exact n6011_0_0j9
  · exact n6011_0_0j10
private theorem n6012_0_0j0 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t0
private theorem n6012_0_0j1 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t1
private theorem n6012_0_0j2 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t2
private theorem n6012_0_0j3 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t3
private theorem n6012_0_0j5 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t5
private theorem n6012_0_0j6 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6012_0_0v (fun _ => activeSpan129) n6012_0_0t6
private theorem n6012_0_0j7 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t7
private theorem n6012_0_0j8 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t8
private theorem n6012_0_0j9 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6012_0_0v (by simp) n6012_0_0t9
private theorem n6012_0_0j4 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6012_valid endpointValue6013_valid endpointPass6012_4
private theorem n6012_0_0j10 : SpanFeatureComponent (atomOwner ⟨6012,by decide⟩) 129 (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) (⟨136160159,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6012_valid endpointValue6013_valid endpointPass6012_10
theorem atomReplay6012 : Numerics.SpanFeatureBounds (atomOwner ⟨6012,by decide⟩) (atomSpan ⟨6012,by decide⟩) (atomLeft ⟨6012,by decide⟩) (atomRight ⟨6012,by decide⟩) := by
  have hs : atomSpan ⟨6012,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6012,by decide⟩ = (⟨5882053799,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6012,by decide⟩ = (⟨136160159,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6012_0_0j0
  · exact n6012_0_0j1
  · exact n6012_0_0j2
  · exact n6012_0_0j3
  · exact n6012_0_0j4
  · exact n6012_0_0j5
  · exact n6012_0_0j6
  · exact n6012_0_0j7
  · exact n6012_0_0j8
  · exact n6012_0_0j9
  · exact n6012_0_0j10
private theorem n6013_0_0j0 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t0
private theorem n6013_0_0j1 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t1
private theorem n6013_0_0j2 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t2
private theorem n6013_0_0j3 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t3
private theorem n6013_0_0j5 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t5
private theorem n6013_0_0j6 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6013_0_0v (fun _ => activeSpan129) n6013_0_0t6
private theorem n6013_0_0j7 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t7
private theorem n6013_0_0j8 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t8
private theorem n6013_0_0j9 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6013_0_0v (by simp) n6013_0_0t9
private theorem n6013_0_0j4 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6013_valid endpointValue6014_valid endpointPass6013_4
private theorem n6013_0_0j10 : SpanFeatureComponent (atomOwner ⟨6013,by decide⟩) 129 (⟨136160159,209715200,by decide,by decide⟩ : ℚ) (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6013_valid endpointValue6014_valid endpointPass6013_10
theorem atomReplay6013 : Numerics.SpanFeatureBounds (atomOwner ⟨6013,by decide⟩) (atomSpan ⟨6013,by decide⟩) (atomLeft ⟨6013,by decide⟩) (atomRight ⟨6013,by decide⟩) := by
  have hs : atomSpan ⟨6013,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6013,by decide⟩ = (⟨136160159,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6013,by decide⟩ = (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6013_0_0j0
  · exact n6013_0_0j1
  · exact n6013_0_0j2
  · exact n6013_0_0j3
  · exact n6013_0_0j4
  · exact n6013_0_0j5
  · exact n6013_0_0j6
  · exact n6013_0_0j7
  · exact n6013_0_0j8
  · exact n6013_0_0j9
  · exact n6013_0_0j10
private theorem n6014_0_0j0 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t0
private theorem n6014_0_0j1 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t1
private theorem n6014_0_0j2 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t2
private theorem n6014_0_0j3 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t3
private theorem n6014_0_0j5 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t5
private theorem n6014_0_0j6 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6014_0_0v (fun _ => activeSpan129) n6014_0_0t6
private theorem n6014_0_0j7 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t7
private theorem n6014_0_0j8 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t8
private theorem n6014_0_0j9 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6014_0_0v (by simp) n6014_0_0t9
private theorem n6014_0_0j4 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6014_valid endpointValue6015_valid endpointPass6014_4
private theorem n6014_0_0j10 : SpanFeatureComponent (atomOwner ⟨6014,by decide⟩) 129 (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) (⟨57443831,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6014_valid endpointValue6015_valid endpointPass6014_10
theorem atomReplay6014 : Numerics.SpanFeatureBounds (atomOwner ⟨6014,by decide⟩) (atomSpan ⟨6014,by decide⟩) (atomLeft ⟨6014,by decide⟩) (atomRight ⟨6014,by decide⟩) := by
  have hs : atomSpan ⟨6014,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6014,by decide⟩ = (⟨5882183701,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6014,by decide⟩ = (⟨57443831,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6014_0_0j0
  · exact n6014_0_0j1
  · exact n6014_0_0j2
  · exact n6014_0_0j3
  · exact n6014_0_0j4
  · exact n6014_0_0j5
  · exact n6014_0_0j6
  · exact n6014_0_0j7
  · exact n6014_0_0j8
  · exact n6014_0_0j9
  · exact n6014_0_0j10
private theorem n6015_0_0j0 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t0
private theorem n6015_0_0j1 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t1
private theorem n6015_0_0j2 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t2
private theorem n6015_0_0j3 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t3
private theorem n6015_0_0j5 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t5
private theorem n6015_0_0j6 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6015_0_0v (fun _ => activeSpan129) n6015_0_0t6
private theorem n6015_0_0j7 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t7
private theorem n6015_0_0j8 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t8
private theorem n6015_0_0j9 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6015_0_0v (by simp) n6015_0_0t9
private theorem n6015_0_0j4 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6015_valid endpointValue6016_valid endpointPass6015_4
private theorem n6015_0_0j10 : SpanFeatureComponent (atomOwner ⟨6015,by decide⟩) 129 (⟨57443831,88473600,by decide,by decide⟩ : ℚ) (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6015_valid endpointValue6016_valid endpointPass6015_10
theorem atomReplay6015 : Numerics.SpanFeatureBounds (atomOwner ⟨6015,by decide⟩) (atomSpan ⟨6015,by decide⟩) (atomLeft ⟨6015,by decide⟩) (atomRight ⟨6015,by decide⟩) := by
  have hs : atomSpan ⟨6015,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6015,by decide⟩ = (⟨57443831,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6015,by decide⟩ = (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6015_0_0j0
  · exact n6015_0_0j1
  · exact n6015_0_0j2
  · exact n6015_0_0j3
  · exact n6015_0_0j4
  · exact n6015_0_0j5
  · exact n6015_0_0j6
  · exact n6015_0_0j7
  · exact n6015_0_0j8
  · exact n6015_0_0j9
  · exact n6015_0_0j10

theorem replayPart187 : CoversIndices AtomReplayed 5984 6016 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5984 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5984
  · intro h
    exact atomReplay5985
  · intro h
    exact atomReplay5986
  · intro h
    exact atomReplay5987
  · intro h
    exact atomReplay5988
  · intro h
    exact atomReplay5989
  · intro h
    exact atomReplay5990
  · intro h
    exact atomReplay5991
  · intro h
    exact atomReplay5992
  · intro h
    exact atomReplay5993
  · intro h
    exact atomReplay5994
  · intro h
    exact atomReplay5995
  · intro h
    exact atomReplay5996
  · intro h
    exact atomReplay5997
  · intro h
    exact atomReplay5998
  · intro h
    exact atomReplay5999
  · intro h
    exact atomReplay6000
  · intro h
    exact atomReplay6001
  · intro h
    exact atomReplay6002
  · intro h
    exact atomReplay6003
  · intro h
    exact atomReplay6004
  · intro h
    exact atomReplay6005
  · intro h
    exact atomReplay6006
  · intro h
    exact atomReplay6007
  · intro h
    exact atomReplay6008
  · intro h
    exact atomReplay6009
  · intro h
    exact atomReplay6010
  · intro h
    exact atomReplay6011
  · intro h
    exact atomReplay6012
  · intro h
    exact atomReplay6013
  · intro h
    exact atomReplay6014
  · intro h
    exact atomReplay6015
end Frankl.CertificateFeature
