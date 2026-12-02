import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part244
import Frankl.CertificateFeatureReplay.Part242
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7808_0_0j0 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t0
private theorem n7808_0_0j1 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t1
private theorem n7808_0_0j2 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t2
private theorem n7808_0_0j3 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t3
private theorem n7808_0_0j5 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t5
private theorem n7808_0_0j6 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7808_0_0v (fun _ => activeSpan132) n7808_0_0t6
private theorem n7808_0_0j7 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t7
private theorem n7808_0_0j8 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t8
private theorem n7808_0_0j9 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7808_0_0v (by simp) n7808_0_0t9
private theorem n7808_0_0j4 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7808_valid endpointValue7809_valid endpointPass7808_4
private theorem n7808_0_0j10 : SpanFeatureComponent (atomOwner ⟨7808,by decide⟩) 132 (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) (⟨139162933,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7808_valid endpointValue7809_valid endpointPass7808_10
theorem atomReplay7808 : Numerics.SpanFeatureBounds (atomOwner ⟨7808,by decide⟩) (atomSpan ⟨7808,by decide⟩) (atomLeft ⟨7808,by decide⟩) (atomRight ⟨7808,by decide⟩) := by
  have hs : atomSpan ⟨7808,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7808,by decide⟩ = (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7808,by decide⟩ = (⟨139162933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7808_0_0j0
  · exact n7808_0_0j1
  · exact n7808_0_0j2
  · exact n7808_0_0j3
  · exact n7808_0_0j4
  · exact n7808_0_0j5
  · exact n7808_0_0j6
  · exact n7808_0_0j7
  · exact n7808_0_0j8
  · exact n7808_0_0j9
  · exact n7808_0_0j10
private theorem n7809_0_0j0 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t0
private theorem n7809_0_0j1 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t1
private theorem n7809_0_0j2 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t2
private theorem n7809_0_0j3 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t3
private theorem n7809_0_0j5 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t5
private theorem n7809_0_0j6 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7809_0_0v (fun _ => activeSpan132) n7809_0_0t6
private theorem n7809_0_0j7 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t7
private theorem n7809_0_0j8 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t8
private theorem n7809_0_0j9 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7809_0_0v (by simp) n7809_0_0t9
private theorem n7809_0_0j4 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7809_valid endpointValue7810_valid endpointPass7809_4
private theorem n7809_0_0j10 : SpanFeatureComponent (atomOwner ⟨7809,by decide⟩) 132 (⟨139162933,209715200,by decide,by decide⟩ : ℚ) (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7809_valid endpointValue7810_valid endpointPass7809_10
theorem atomReplay7809 : Numerics.SpanFeatureBounds (atomOwner ⟨7809,by decide⟩) (atomSpan ⟨7809,by decide⟩) (atomLeft ⟨7809,by decide⟩) (atomRight ⟨7809,by decide⟩) := by
  have hs : atomSpan ⟨7809,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7809,by decide⟩ = (⟨139162933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7809,by decide⟩ = (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7809_0_0j0
  · exact n7809_0_0j1
  · exact n7809_0_0j2
  · exact n7809_0_0j3
  · exact n7809_0_0j4
  · exact n7809_0_0j5
  · exact n7809_0_0j6
  · exact n7809_0_0j7
  · exact n7809_0_0j8
  · exact n7809_0_0j9
  · exact n7809_0_0j10
private theorem n7810_0_0j0 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t0
private theorem n7810_0_0j1 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t1
private theorem n7810_0_0j2 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t2
private theorem n7810_0_0j3 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t3
private theorem n7810_0_0j5 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t5
private theorem n7810_0_0j6 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7810_0_0v (fun _ => activeSpan132) n7810_0_0t6
private theorem n7810_0_0j7 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t7
private theorem n7810_0_0j8 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t8
private theorem n7810_0_0j9 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7810_0_0v (by simp) n7810_0_0t9
private theorem n7810_0_0j4 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7810_valid endpointValue7811_valid endpointPass7810_4
private theorem n7810_0_0j10 : SpanFeatureComponent (atomOwner ⟨7810,by decide⟩) 132 (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) (⟨469687483,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7810_valid endpointValue7811_valid endpointPass7810_10
theorem atomReplay7810 : Numerics.SpanFeatureBounds (atomOwner ⟨7810,by decide⟩) (atomSpan ⟨7810,by decide⟩) (atomLeft ⟨7810,by decide⟩) (atomRight ⟨7810,by decide⟩) := by
  have hs : atomSpan ⟨7810,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7810,by decide⟩ = (⟨6011919313,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7810,by decide⟩ = (⟨469687483,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7810_0_0j0
  · exact n7810_0_0j1
  · exact n7810_0_0j2
  · exact n7810_0_0j3
  · exact n7810_0_0j4
  · exact n7810_0_0j5
  · exact n7810_0_0j6
  · exact n7810_0_0j7
  · exact n7810_0_0j8
  · exact n7810_0_0j9
  · exact n7810_0_0j10
private theorem n7811_0_0j0 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t0
private theorem n7811_0_0j1 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t1
private theorem n7811_0_0j2 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t2
private theorem n7811_0_0j3 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t3
private theorem n7811_0_0j5 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t5
private theorem n7811_0_0j6 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7811_0_0v (fun _ => activeSpan132) n7811_0_0t6
private theorem n7811_0_0j7 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t7
private theorem n7811_0_0j8 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t8
private theorem n7811_0_0j9 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7811_0_0v (by simp) n7811_0_0t9
private theorem n7811_0_0j4 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7811_valid endpointValue7812_valid endpointPass7811_4
private theorem n7811_0_0j10 : SpanFeatureComponent (atomOwner ⟨7811,by decide⟩) 132 (⟨469687483,707788800,by decide,by decide⟩ : ℚ) (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7811_valid endpointValue7812_valid endpointPass7811_10
theorem atomReplay7811 : Numerics.SpanFeatureBounds (atomOwner ⟨7811,by decide⟩) (atomSpan ⟨7811,by decide⟩) (atomLeft ⟨7811,by decide⟩) (atomRight ⟨7811,by decide⟩) := by
  have hs : atomSpan ⟨7811,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7811,by decide⟩ = (⟨469687483,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7811,by decide⟩ = (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7811_0_0j0
  · exact n7811_0_0j1
  · exact n7811_0_0j2
  · exact n7811_0_0j3
  · exact n7811_0_0j4
  · exact n7811_0_0j5
  · exact n7811_0_0j6
  · exact n7811_0_0j7
  · exact n7811_0_0j8
  · exact n7811_0_0j9
  · exact n7811_0_0j10
private theorem n7812_0_0j0 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t0
private theorem n7812_0_0j1 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t1
private theorem n7812_0_0j2 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t2
private theorem n7812_0_0j3 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t3
private theorem n7812_0_0j5 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t5
private theorem n7812_0_0j6 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7812_0_0v (fun _ => activeSpan132) n7812_0_0t6
private theorem n7812_0_0j7 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t7
private theorem n7812_0_0j8 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t8
private theorem n7812_0_0j9 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7812_0_0v (by simp) n7812_0_0t9
private theorem n7812_0_0j4 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7812_valid endpointValue7813_valid endpointPass7812_4
private theorem n7812_0_0j10 : SpanFeatureComponent (atomOwner ⟨7812,by decide⟩) 132 (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7812_valid endpointValue7813_valid endpointPass7812_10
theorem atomReplay7812 : Numerics.SpanFeatureBounds (atomOwner ⟨7812,by decide⟩) (atomSpan ⟨7812,by decide⟩) (atomLeft ⟨7812,by decide⟩) (atomRight ⟨7812,by decide⟩) := by
  have hs : atomSpan ⟨7812,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7812,by decide⟩ = (⟨1113348169,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7812,by decide⟩ = (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7812_0_0j0
  · exact n7812_0_0j1
  · exact n7812_0_0j2
  · exact n7812_0_0j3
  · exact n7812_0_0j4
  · exact n7812_0_0j5
  · exact n7812_0_0j6
  · exact n7812_0_0j7
  · exact n7812_0_0j8
  · exact n7812_0_0j9
  · exact n7812_0_0j10
private theorem n7813_0_0j0 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t0
private theorem n7813_0_0j1 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t1
private theorem n7813_0_0j2 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t2
private theorem n7813_0_0j3 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t3
private theorem n7813_0_0j5 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t5
private theorem n7813_0_0j6 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7813_0_0v (fun _ => activeSpan132) n7813_0_0t6
private theorem n7813_0_0j7 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t7
private theorem n7813_0_0j8 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t8
private theorem n7813_0_0j9 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7813_0_0v (by simp) n7813_0_0t9
private theorem n7813_0_0j4 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7813_valid endpointValue7814_valid endpointPass7813_4
private theorem n7813_0_0j10 : SpanFeatureComponent (atomOwner ⟨7813,by decide⟩) 132 (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7813_valid endpointValue7814_valid endpointPass7813_10
theorem atomReplay7813 : Numerics.SpanFeatureBounds (atomOwner ⟨7813,by decide⟩) (atomSpan ⟨7813,by decide⟩) (atomLeft ⟨7813,by decide⟩) (atomRight ⟨7813,by decide⟩) := by
  have hs : atomSpan ⟨7813,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7813,by decide⟩ = (⟨3757600189,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7813,by decide⟩ = (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7813_0_0j0
  · exact n7813_0_0j1
  · exact n7813_0_0j2
  · exact n7813_0_0j3
  · exact n7813_0_0j4
  · exact n7813_0_0j5
  · exact n7813_0_0j6
  · exact n7813_0_0j7
  · exact n7813_0_0j8
  · exact n7813_0_0j9
  · exact n7813_0_0j10
private theorem n7814_0_0j0 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t0
private theorem n7814_0_0j1 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t1
private theorem n7814_0_0j2 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t2
private theorem n7814_0_0j3 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t3
private theorem n7814_0_0j5 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t5
private theorem n7814_0_0j6 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7814_0_0v (fun _ => activeSpan132) n7814_0_0t6
private theorem n7814_0_0j7 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t7
private theorem n7814_0_0j8 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t8
private theorem n7814_0_0j9 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7814_0_0v (by simp) n7814_0_0t9
private theorem n7814_0_0j4 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7814_valid endpointValue7815_valid endpointPass7814_4
private theorem n7814_0_0j10 : SpanFeatureComponent (atomOwner ⟨7814,by decide⟩) 132 (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) (⟨434919,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7814_valid endpointValue7815_valid endpointPass7814_10
theorem atomReplay7814 : Numerics.SpanFeatureBounds (atomOwner ⟨7814,by decide⟩) (atomSpan ⟨7814,by decide⟩) (atomLeft ⟨7814,by decide⟩) (atomRight ⟨7814,by decide⟩) := by
  have hs : atomSpan ⟨7814,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7814,by decide⟩ = (⟨30061201753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7814,by decide⟩ = (⟨434919,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7814_0_0j0
  · exact n7814_0_0j1
  · exact n7814_0_0j2
  · exact n7814_0_0j3
  · exact n7814_0_0j4
  · exact n7814_0_0j5
  · exact n7814_0_0j6
  · exact n7814_0_0j7
  · exact n7814_0_0j8
  · exact n7814_0_0j9
  · exact n7814_0_0j10
private theorem n7815_0_0j0 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t0
private theorem n7815_0_0j1 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t1
private theorem n7815_0_0j2 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t2
private theorem n7815_0_0j3 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t3
private theorem n7815_0_0j5 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t5
private theorem n7815_0_0j6 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7815_0_0v (fun _ => activeSpan132) n7815_0_0t6
private theorem n7815_0_0j7 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t7
private theorem n7815_0_0j8 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t8
private theorem n7815_0_0j9 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7815_0_0v (by simp) n7815_0_0t9
private theorem n7815_0_0j4 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7815_valid endpointValue7816_valid endpointPass7815_4
private theorem n7815_0_0j10 : SpanFeatureComponent (atomOwner ⟨7815,by decide⟩) 132 (⟨434919,655360,by decide,by decide⟩ : ℚ) (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7815_valid endpointValue7816_valid endpointPass7815_10
theorem atomReplay7815 : Numerics.SpanFeatureBounds (atomOwner ⟨7815,by decide⟩) (atomSpan ⟨7815,by decide⟩) (atomLeft ⟨7815,by decide⟩) (atomRight ⟨7815,by decide⟩) := by
  have hs : atomSpan ⟨7815,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7815,by decide⟩ = (⟨434919,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7815,by decide⟩ = (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7815_0_0j0
  · exact n7815_0_0j1
  · exact n7815_0_0j2
  · exact n7815_0_0j3
  · exact n7815_0_0j4
  · exact n7815_0_0j5
  · exact n7815_0_0j6
  · exact n7815_0_0j7
  · exact n7815_0_0j8
  · exact n7815_0_0j9
  · exact n7815_0_0j10
private theorem n7816_0_0j0 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t0
private theorem n7816_0_0j1 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t1
private theorem n7816_0_0j2 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t2
private theorem n7816_0_0j3 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t3
private theorem n7816_0_0j5 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t5
private theorem n7816_0_0j6 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7816_0_0v (fun _ => activeSpan132) n7816_0_0t6
private theorem n7816_0_0j7 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t7
private theorem n7816_0_0j8 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t8
private theorem n7816_0_0j9 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7816_0_0v (by simp) n7816_0_0t9
private theorem n7816_0_0j4 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7816_valid endpointValue7817_valid endpointPass7816_4
private theorem n7816_0_0j10 : SpanFeatureComponent (atomOwner ⟨7816,by decide⟩) 132 (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7816_valid endpointValue7817_valid endpointPass7816_10
theorem atomReplay7816 : Numerics.SpanFeatureBounds (atomOwner ⟨7816,by decide⟩) (atomSpan ⟨7816,by decide⟩) (atomLeft ⟨7816,by decide⟩) (atomRight ⟨7816,by decide⟩) := by
  have hs : atomSpan ⟨7816,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7816,by decide⟩ = (⟨30062000087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7816,by decide⟩ = (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7816_0_0j0
  · exact n7816_0_0j1
  · exact n7816_0_0j2
  · exact n7816_0_0j3
  · exact n7816_0_0j4
  · exact n7816_0_0j5
  · exact n7816_0_0j6
  · exact n7816_0_0j7
  · exact n7816_0_0j8
  · exact n7816_0_0j9
  · exact n7816_0_0j10
private theorem n7817_0_0j0 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t0
private theorem n7817_0_0j1 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t1
private theorem n7817_0_0j2 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t2
private theorem n7817_0_0j3 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t3
private theorem n7817_0_0j5 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t5
private theorem n7817_0_0j6 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7817_0_0v (fun _ => activeSpan132) n7817_0_0t6
private theorem n7817_0_0j7 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t7
private theorem n7817_0_0j8 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t8
private theorem n7817_0_0j9 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7817_0_0v (by simp) n7817_0_0t9
private theorem n7817_0_0j4 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7817_valid endpointValue7818_valid endpointPass7817_4
private theorem n7817_0_0j10 : SpanFeatureComponent (atomOwner ⟨7817,by decide⟩) 132 (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7817_valid endpointValue7818_valid endpointPass7817_10
theorem atomReplay7817 : Numerics.SpanFeatureBounds (atomOwner ⟨7817,by decide⟩) (atomSpan ⟨7817,by decide⟩) (atomLeft ⟨7817,by decide⟩) (atomRight ⟨7817,by decide⟩) := by
  have hs : atomSpan ⟨7817,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7817,by decide⟩ = (⟨3757799771,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7817,by decide⟩ = (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7817_0_0j0
  · exact n7817_0_0j1
  · exact n7817_0_0j2
  · exact n7817_0_0j3
  · exact n7817_0_0j4
  · exact n7817_0_0j5
  · exact n7817_0_0j6
  · exact n7817_0_0j7
  · exact n7817_0_0j8
  · exact n7817_0_0j9
  · exact n7817_0_0j10
private theorem n7818_0_0j0 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t0
private theorem n7818_0_0j1 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t1
private theorem n7818_0_0j2 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t2
private theorem n7818_0_0j3 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t3
private theorem n7818_0_0j5 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t5
private theorem n7818_0_0j6 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7818_0_0v (fun _ => activeSpan132) n7818_0_0t6
private theorem n7818_0_0j7 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t7
private theorem n7818_0_0j8 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t8
private theorem n7818_0_0j9 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7818_0_0v (by simp) n7818_0_0t9
private theorem n7818_0_0j4 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7818_valid endpointValue7819_valid endpointPass7818_4
private theorem n7818_0_0j10 : SpanFeatureComponent (atomOwner ⟨7818,by decide⟩) 132 (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) (⟨469737377,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7818_valid endpointValue7819_valid endpointPass7818_10
theorem atomReplay7818 : Numerics.SpanFeatureBounds (atomOwner ⟨7818,by decide⟩) (atomSpan ⟨7818,by decide⟩) (atomLeft ⟨7818,by decide⟩) (atomRight ⟨7818,by decide⟩) := by
  have hs : atomSpan ⟨7818,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7818,by decide⟩ = (⟨1113436871,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7818,by decide⟩ = (⟨469737377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7818_0_0j0
  · exact n7818_0_0j1
  · exact n7818_0_0j2
  · exact n7818_0_0j3
  · exact n7818_0_0j4
  · exact n7818_0_0j5
  · exact n7818_0_0j6
  · exact n7818_0_0j7
  · exact n7818_0_0j8
  · exact n7818_0_0j9
  · exact n7818_0_0j10
private theorem n7819_0_0j0 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t0
private theorem n7819_0_0j1 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t1
private theorem n7819_0_0j2 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t2
private theorem n7819_0_0j3 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t3
private theorem n7819_0_0j5 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t5
private theorem n7819_0_0j6 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7819_0_0v (fun _ => activeSpan132) n7819_0_0t6
private theorem n7819_0_0j7 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t7
private theorem n7819_0_0j8 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t8
private theorem n7819_0_0j9 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7819_0_0v (by simp) n7819_0_0t9
private theorem n7819_0_0j4 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7819_valid endpointValue7820_valid endpointPass7819_4
private theorem n7819_0_0j10 : SpanFeatureComponent (atomOwner ⟨7819,by decide⟩) 132 (⟨469737377,707788800,by decide,by decide⟩ : ℚ) (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7819_valid endpointValue7820_valid endpointPass7819_10
theorem atomReplay7819 : Numerics.SpanFeatureBounds (atomOwner ⟨7819,by decide⟩) (atomSpan ⟨7819,by decide⟩) (atomLeft ⟨7819,by decide⟩) (atomRight ⟨7819,by decide⟩) := by
  have hs : atomSpan ⟨7819,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7819,by decide⟩ = (⟨469737377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7819,by decide⟩ = (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7819_0_0j0
  · exact n7819_0_0j1
  · exact n7819_0_0j2
  · exact n7819_0_0j3
  · exact n7819_0_0j4
  · exact n7819_0_0j5
  · exact n7819_0_0j6
  · exact n7819_0_0j7
  · exact n7819_0_0j8
  · exact n7819_0_0j9
  · exact n7819_0_0j10
private theorem n7820_0_0j0 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t0
private theorem n7820_0_0j1 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t1
private theorem n7820_0_0j2 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t2
private theorem n7820_0_0j3 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t3
private theorem n7820_0_0j5 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t5
private theorem n7820_0_0j6 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7820_0_0v (fun _ => activeSpan132) n7820_0_0t6
private theorem n7820_0_0j7 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t7
private theorem n7820_0_0j8 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t8
private theorem n7820_0_0j9 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7820_0_0v (by simp) n7820_0_0t9
private theorem n7820_0_0j4 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7820_valid endpointValue7821_valid endpointPass7820_4
private theorem n7820_0_0j10 : SpanFeatureComponent (atomOwner ⟨7820,by decide⟩) 132 (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) (⟨139185107,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7820_valid endpointValue7821_valid endpointPass7820_10
theorem atomReplay7820 : Numerics.SpanFeatureBounds (atomOwner ⟨7820,by decide⟩) (atomSpan ⟨7820,by decide⟩) (atomLeft ⟨7820,by decide⟩) (atomRight ⟨7820,by decide⟩) := by
  have hs : atomSpan ⟨7820,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7820,by decide⟩ = (⟨6012717599,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7820,by decide⟩ = (⟨139185107,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7820_0_0j0
  · exact n7820_0_0j1
  · exact n7820_0_0j2
  · exact n7820_0_0j3
  · exact n7820_0_0j4
  · exact n7820_0_0j5
  · exact n7820_0_0j6
  · exact n7820_0_0j7
  · exact n7820_0_0j8
  · exact n7820_0_0j9
  · exact n7820_0_0j10
private theorem n7821_0_0j0 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t0
private theorem n7821_0_0j1 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t1
private theorem n7821_0_0j2 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t2
private theorem n7821_0_0j3 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t3
private theorem n7821_0_0j5 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t5
private theorem n7821_0_0j6 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7821_0_0v (fun _ => activeSpan132) n7821_0_0t6
private theorem n7821_0_0j7 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t7
private theorem n7821_0_0j8 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t8
private theorem n7821_0_0j9 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7821_0_0v (by simp) n7821_0_0t9
private theorem n7821_0_0j4 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7821_valid endpointValue7822_valid endpointPass7821_4
private theorem n7821_0_0j10 : SpanFeatureComponent (atomOwner ⟨7821,by decide⟩) 132 (⟨139185107,209715200,by decide,by decide⟩ : ℚ) (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7821_valid endpointValue7822_valid endpointPass7821_10
theorem atomReplay7821 : Numerics.SpanFeatureBounds (atomOwner ⟨7821,by decide⟩) (atomSpan ⟨7821,by decide⟩) (atomLeft ⟨7821,by decide⟩) (atomRight ⟨7821,by decide⟩) := by
  have hs : atomSpan ⟨7821,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7821,by decide⟩ = (⟨139185107,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7821,by decide⟩ = (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7821_0_0j0
  · exact n7821_0_0j1
  · exact n7821_0_0j2
  · exact n7821_0_0j3
  · exact n7821_0_0j4
  · exact n7821_0_0j5
  · exact n7821_0_0j6
  · exact n7821_0_0j7
  · exact n7821_0_0j8
  · exact n7821_0_0j9
  · exact n7821_0_0j10
private theorem n7822_0_0j0 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t0
private theorem n7822_0_0j1 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t1
private theorem n7822_0_0j2 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t2
private theorem n7822_0_0j3 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t3
private theorem n7822_0_0j5 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t5
private theorem n7822_0_0j6 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7822_0_0v (fun _ => activeSpan132) n7822_0_0t6
private theorem n7822_0_0j7 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t7
private theorem n7822_0_0j8 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t8
private theorem n7822_0_0j9 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7822_0_0v (by simp) n7822_0_0t9
private theorem n7822_0_0j4 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7822_valid endpointValue7823_valid endpointPass7822_4
private theorem n7822_0_0j10 : SpanFeatureComponent (atomOwner ⟨7822,by decide⟩) 132 (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) (⟨448,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7822_valid endpointValue7823_valid endpointPass7822_10
theorem atomReplay7822 : Numerics.SpanFeatureBounds (atomOwner ⟨7822,by decide⟩) (atomSpan ⟨7822,by decide⟩) (atomLeft ⟨7822,by decide⟩) (atomRight ⟨7822,by decide⟩) := by
  have hs : atomSpan ⟨7822,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7822,by decide⟩ = (⟨30064377473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7822,by decide⟩ = (⟨448,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7822_0_0j0
  · exact n7822_0_0j1
  · exact n7822_0_0j2
  · exact n7822_0_0j3
  · exact n7822_0_0j4
  · exact n7822_0_0j5
  · exact n7822_0_0j6
  · exact n7822_0_0j7
  · exact n7822_0_0j8
  · exact n7822_0_0j9
  · exact n7822_0_0j10
private theorem n7823_0_0j0 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t0
private theorem n7823_0_0j1 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t1
private theorem n7823_0_0j2 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t2
private theorem n7823_0_0j3 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t3
private theorem n7823_0_0j5 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t5
private theorem n7823_0_0j6 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7823_0_0v (fun _ => activeSpan132) n7823_0_0t6
private theorem n7823_0_0j7 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t7
private theorem n7823_0_0j8 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t8
private theorem n7823_0_0j9 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7823_0_0v (by simp) n7823_0_0t9
private theorem n7823_0_0j4 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7823_valid endpointValue7824_valid endpointPass7823_4
private theorem n7823_0_0j10 : SpanFeatureComponent (atomOwner ⟨7823,by decide⟩) 132 (⟨448,675,by decide,by decide⟩ : ℚ) (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7823_valid endpointValue7824_valid endpointPass7823_10
theorem atomReplay7823 : Numerics.SpanFeatureBounds (atomOwner ⟨7823,by decide⟩) (atomSpan ⟨7823,by decide⟩) (atomLeft ⟨7823,by decide⟩) (atomRight ⟨7823,by decide⟩) := by
  have hs : atomSpan ⟨7823,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7823,by decide⟩ = (⟨448,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7823,by decide⟩ = (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7823_0_0j0
  · exact n7823_0_0j1
  · exact n7823_0_0j2
  · exact n7823_0_0j3
  · exact n7823_0_0j4
  · exact n7823_0_0j5
  · exact n7823_0_0j6
  · exact n7823_0_0j7
  · exact n7823_0_0j8
  · exact n7823_0_0j9
  · exact n7823_0_0j10
private theorem n7824_0_0j0 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t0
private theorem n7824_0_0j1 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t1
private theorem n7824_0_0j2 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t2
private theorem n7824_0_0j3 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t3
private theorem n7824_0_0j5 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t5
private theorem n7824_0_0j6 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7824_0_0v (fun _ => activeSpan132) n7824_0_0t6
private theorem n7824_0_0j7 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t7
private theorem n7824_0_0j8 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t8
private theorem n7824_0_0j9 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7824_0_0v (by simp) n7824_0_0t9
private theorem n7824_0_0j4 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7824_valid endpointValue7825_valid endpointPass7824_4
private theorem n7824_0_0j10 : SpanFeatureComponent (atomOwner ⟨7824,by decide⟩) 132 (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7824_valid endpointValue7825_valid endpointPass7824_10
theorem atomReplay7824 : Numerics.SpanFeatureBounds (atomOwner ⟨7824,by decide⟩) (atomSpan ⟨7824,by decide⟩) (atomLeft ⟨7824,by decide⟩) (atomRight ⟨7824,by decide⟩) := by
  have hs : atomSpan ⟨7824,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7824,by decide⟩ = (⟨1113524589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7824,by decide⟩ = (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7824_0_0j0
  · exact n7824_0_0j1
  · exact n7824_0_0j2
  · exact n7824_0_0j3
  · exact n7824_0_0j4
  · exact n7824_0_0j5
  · exact n7824_0_0j6
  · exact n7824_0_0j7
  · exact n7824_0_0j8
  · exact n7824_0_0j9
  · exact n7824_0_0j10
private theorem n7825_0_0j0 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t0
private theorem n7825_0_0j1 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t1
private theorem n7825_0_0j2 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t2
private theorem n7825_0_0j3 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t3
private theorem n7825_0_0j5 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t5
private theorem n7825_0_0j6 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7825_0_0v (fun _ => activeSpan132) n7825_0_0t6
private theorem n7825_0_0j7 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t7
private theorem n7825_0_0j8 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t8
private theorem n7825_0_0j9 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7825_0_0v (by simp) n7825_0_0t9
private theorem n7825_0_0j4 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7825_valid endpointValue7826_valid endpointPass7825_4
private theorem n7825_0_0j10 : SpanFeatureComponent (atomOwner ⟨7825,by decide⟩) 132 (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7825_valid endpointValue7826_valid endpointPass7825_10
theorem atomReplay7825 : Numerics.SpanFeatureBounds (atomOwner ⟨7825,by decide⟩) (atomSpan ⟨7825,by decide⟩) (atomLeft ⟨7825,by decide⟩) (atomRight ⟨7825,by decide⟩) := by
  have hs : atomSpan ⟨7825,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7825,by decide⟩ = (⟨751638899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7825,by decide⟩ = (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7825_0_0j0
  · exact n7825_0_0j1
  · exact n7825_0_0j2
  · exact n7825_0_0j3
  · exact n7825_0_0j4
  · exact n7825_0_0j5
  · exact n7825_0_0j6
  · exact n7825_0_0j7
  · exact n7825_0_0j8
  · exact n7825_0_0j9
  · exact n7825_0_0j10
private theorem n7826_0_0j0 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t0
private theorem n7826_0_0j1 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t1
private theorem n7826_0_0j2 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t2
private theorem n7826_0_0j3 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t3
private theorem n7826_0_0j5 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t5
private theorem n7826_0_0j6 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7826_0_0v (fun _ => activeSpan132) n7826_0_0t6
private theorem n7826_0_0j7 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t7
private theorem n7826_0_0j8 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t8
private theorem n7826_0_0j9 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7826_0_0v (by simp) n7826_0_0t9
private theorem n7826_0_0j4 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7826_valid endpointValue7827_valid endpointPass7826_4
private theorem n7826_0_0j10 : SpanFeatureComponent (atomOwner ⟨7826,by decide⟩) 132 (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) (⟨17399501,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7826_valid endpointValue7827_valid endpointPass7826_10
theorem atomReplay7826 : Numerics.SpanFeatureBounds (atomOwner ⟨7826,by decide⟩) (atomSpan ⟨7826,by decide⟩) (atomLeft ⟨7826,by decide⟩) (atomRight ⟨7826,by decide⟩) := by
  have hs : atomSpan ⟨7826,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7826,by decide⟩ = (⟨30065947237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7826,by decide⟩ = (⟨17399501,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7826_0_0j0
  · exact n7826_0_0j1
  · exact n7826_0_0j2
  · exact n7826_0_0j3
  · exact n7826_0_0j4
  · exact n7826_0_0j5
  · exact n7826_0_0j6
  · exact n7826_0_0j7
  · exact n7826_0_0j8
  · exact n7826_0_0j9
  · exact n7826_0_0j10
private theorem n7827_0_0j0 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t0
private theorem n7827_0_0j1 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t1
private theorem n7827_0_0j2 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t2
private theorem n7827_0_0j3 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t3
private theorem n7827_0_0j5 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t5
private theorem n7827_0_0j6 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7827_0_0v (fun _ => activeSpan132) n7827_0_0t6
private theorem n7827_0_0j7 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t7
private theorem n7827_0_0j8 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t8
private theorem n7827_0_0j9 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7827_0_0v (by simp) n7827_0_0t9
private theorem n7827_0_0j4 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7827_valid endpointValue7828_valid endpointPass7827_4
private theorem n7827_0_0j10 : SpanFeatureComponent (atomOwner ⟨7827,by decide⟩) 132 (⟨17399501,26214400,by decide,by decide⟩ : ℚ) (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7827_valid endpointValue7828_valid endpointPass7827_10
theorem atomReplay7827 : Numerics.SpanFeatureBounds (atomOwner ⟨7827,by decide⟩) (atomSpan ⟨7827,by decide⟩) (atomLeft ⟨7827,by decide⟩) (atomRight ⟨7827,by decide⟩) := by
  have hs : atomSpan ⟨7827,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7827,by decide⟩ = (⟨17399501,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7827,by decide⟩ = (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7827_0_0j0
  · exact n7827_0_0j1
  · exact n7827_0_0j2
  · exact n7827_0_0j3
  · exact n7827_0_0j4
  · exact n7827_0_0j5
  · exact n7827_0_0j6
  · exact n7827_0_0j7
  · exact n7827_0_0j8
  · exact n7827_0_0j9
  · exact n7827_0_0j10
private theorem n7828_0_0j0 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t0
private theorem n7828_0_0j1 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t1
private theorem n7828_0_0j2 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t2
private theorem n7828_0_0j3 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t3
private theorem n7828_0_0j5 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t5
private theorem n7828_0_0j6 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7828_0_0v (fun _ => activeSpan132) n7828_0_0t6
private theorem n7828_0_0j7 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t7
private theorem n7828_0_0j8 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t8
private theorem n7828_0_0j9 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7828_0_0v (by simp) n7828_0_0t9
private theorem n7828_0_0j4 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7828_valid endpointValue7829_valid endpointPass7828_4
private theorem n7828_0_0j10 : SpanFeatureComponent (atomOwner ⟨7828,by decide⟩) 132 (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7828_valid endpointValue7829_valid endpointPass7828_10
theorem atomReplay7828 : Numerics.SpanFeatureBounds (atomOwner ⟨7828,by decide⟩) (atomSpan ⟨7828,by decide⟩) (atomLeft ⟨7828,by decide⟩) (atomRight ⟨7828,by decide⟩) := by
  have hs : atomSpan ⟨7828,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7828,by decide⟩ = (⟨30066727427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7828,by decide⟩ = (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7828_0_0j0
  · exact n7828_0_0j1
  · exact n7828_0_0j2
  · exact n7828_0_0j3
  · exact n7828_0_0j4
  · exact n7828_0_0j5
  · exact n7828_0_0j6
  · exact n7828_0_0j7
  · exact n7828_0_0j8
  · exact n7828_0_0j9
  · exact n7828_0_0j10
private theorem n7829_0_0j0 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t0
private theorem n7829_0_0j1 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t1
private theorem n7829_0_0j2 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t2
private theorem n7829_0_0j3 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t3
private theorem n7829_0_0j5 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t5
private theorem n7829_0_0j6 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7829_0_0v (fun _ => activeSpan132) n7829_0_0t6
private theorem n7829_0_0j7 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t7
private theorem n7829_0_0j8 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t8
private theorem n7829_0_0j9 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7829_0_0v (by simp) n7829_0_0t9
private theorem n7829_0_0j4 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7829_valid endpointValue7830_valid endpointPass7829_4
private theorem n7829_0_0j10 : SpanFeatureComponent (atomOwner ⟨7829,by decide⟩) 132 (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) (⟨44544451,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7829_valid endpointValue7830_valid endpointPass7829_10
theorem atomReplay7829 : Numerics.SpanFeatureBounds (atomOwner ⟨7829,by decide⟩) (atomSpan ⟨7829,by decide⟩) (atomLeft ⟨7829,by decide⟩) (atomRight ⟨7829,by decide⟩) := by
  have hs : atomSpan ⟨7829,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7829,by decide⟩ = (⟨3758389541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7829,by decide⟩ = (⟨44544451,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7829_0_0j0
  · exact n7829_0_0j1
  · exact n7829_0_0j2
  · exact n7829_0_0j3
  · exact n7829_0_0j4
  · exact n7829_0_0j5
  · exact n7829_0_0j6
  · exact n7829_0_0j7
  · exact n7829_0_0j8
  · exact n7829_0_0j9
  · exact n7829_0_0j10
private theorem n7830_0_0j0 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t0
private theorem n7830_0_0j1 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t1
private theorem n7830_0_0j2 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t2
private theorem n7830_0_0j3 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t3
private theorem n7830_0_0j5 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t5
private theorem n7830_0_0j6 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7830_0_0v (fun _ => activeSpan132) n7830_0_0t6
private theorem n7830_0_0j7 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t7
private theorem n7830_0_0j8 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t8
private theorem n7830_0_0j9 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7830_0_0v (by simp) n7830_0_0t9
private theorem n7830_0_0j4 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7830_valid endpointValue7831_valid endpointPass7830_4
private theorem n7830_0_0j10 : SpanFeatureComponent (atomOwner ⟨7830,by decide⟩) 132 (⟨44544451,67108864,by decide,by decide⟩ : ℚ) (⟨58726351,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7830_valid endpointValue7831_valid endpointPass7830_10
theorem atomReplay7830 : Numerics.SpanFeatureBounds (atomOwner ⟨7830,by decide⟩) (atomSpan ⟨7830,by decide⟩) (atomLeft ⟨7830,by decide⟩) (atomRight ⟨7830,by decide⟩) := by
  have hs : atomSpan ⟨7830,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7830,by decide⟩ = (⟨44544451,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7830,by decide⟩ = (⟨58726351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7830_0_0j0
  · exact n7830_0_0j1
  · exact n7830_0_0j2
  · exact n7830_0_0j3
  · exact n7830_0_0j4
  · exact n7830_0_0j5
  · exact n7830_0_0j6
  · exact n7830_0_0j7
  · exact n7830_0_0j8
  · exact n7830_0_0j9
  · exact n7830_0_0j10
private theorem n7831_0_0j0 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t0
private theorem n7831_0_0j1 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t1
private theorem n7831_0_0j2 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t2
private theorem n7831_0_0j3 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t3
private theorem n7831_0_0j5 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t5
private theorem n7831_0_0j6 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7831_0_0v (fun _ => activeSpan132) n7831_0_0t6
private theorem n7831_0_0j7 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t7
private theorem n7831_0_0j8 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t8
private theorem n7831_0_0j9 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7831_0_0v (by simp) n7831_0_0t9
private theorem n7831_0_0j4 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7831_valid endpointValue7832_valid endpointPass7831_4
private theorem n7831_0_0j10 : SpanFeatureComponent (atomOwner ⟨7831,by decide⟩) 132 (⟨58726351,88473600,by decide,by decide⟩ : ℚ) (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7831_valid endpointValue7832_valid endpointPass7831_10
theorem atomReplay7831 : Numerics.SpanFeatureBounds (atomOwner ⟨7831,by decide⟩) (atomSpan ⟨7831,by decide⟩) (atomLeft ⟨7831,by decide⟩) (atomRight ⟨7831,by decide⟩) := by
  have hs : atomSpan ⟨7831,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7831,by decide⟩ = (⟨58726351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7831,by decide⟩ = (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7831_0_0j0
  · exact n7831_0_0j1
  · exact n7831_0_0j2
  · exact n7831_0_0j3
  · exact n7831_0_0j4
  · exact n7831_0_0j5
  · exact n7831_0_0j6
  · exact n7831_0_0j7
  · exact n7831_0_0j8
  · exact n7831_0_0j9
  · exact n7831_0_0j10
private theorem n7832_0_0j0 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t0
private theorem n7832_0_0j1 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t1
private theorem n7832_0_0j2 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t2
private theorem n7832_0_0j3 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t3
private theorem n7832_0_0j5 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t5
private theorem n7832_0_0j6 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7832_0_0v (fun _ => activeSpan132) n7832_0_0t6
private theorem n7832_0_0j7 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t7
private theorem n7832_0_0j8 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t8
private theorem n7832_0_0j9 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7832_0_0v (by simp) n7832_0_0t9
private theorem n7832_0_0j4 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7832_valid endpointValue7833_valid endpointPass7832_4
private theorem n7832_0_0j10 : SpanFeatureComponent (atomOwner ⟨7832,by decide⟩) 132 (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) (⟨139206777,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7832_valid endpointValue7833_valid endpointPass7832_10
theorem atomReplay7832 : Numerics.SpanFeatureBounds (atomOwner ⟨7832,by decide⟩) (atomSpan ⟨7832,by decide⟩) (atomLeft ⟨7832,by decide⟩) (atomRight ⟨7832,by decide⟩) := by
  have hs : atomSpan ⟨7832,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7832,by decide⟩ = (⟨30068278183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7832,by decide⟩ = (⟨139206777,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7832_0_0j0
  · exact n7832_0_0j1
  · exact n7832_0_0j2
  · exact n7832_0_0j3
  · exact n7832_0_0j4
  · exact n7832_0_0j5
  · exact n7832_0_0j6
  · exact n7832_0_0j7
  · exact n7832_0_0j8
  · exact n7832_0_0j9
  · exact n7832_0_0j10
private theorem n7833_0_0j0 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t0
private theorem n7833_0_0j1 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t1
private theorem n7833_0_0j2 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t2
private theorem n7833_0_0j3 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t3
private theorem n7833_0_0j5 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t5
private theorem n7833_0_0j6 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7833_0_0v (fun _ => activeSpan132) n7833_0_0t6
private theorem n7833_0_0j7 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t7
private theorem n7833_0_0j8 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t8
private theorem n7833_0_0j9 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7833_0_0v (by simp) n7833_0_0t9
private theorem n7833_0_0j4 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7833_valid endpointValue7834_valid endpointPass7833_4
private theorem n7833_0_0j10 : SpanFeatureComponent (atomOwner ⟨7833,by decide⟩) 132 (⟨139206777,209715200,by decide,by decide⟩ : ℚ) (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7833_valid endpointValue7834_valid endpointPass7833_10
theorem atomReplay7833 : Numerics.SpanFeatureBounds (atomOwner ⟨7833,by decide⟩) (atomSpan ⟨7833,by decide⟩) (atomLeft ⟨7833,by decide⟩) (atomRight ⟨7833,by decide⟩) := by
  have hs : atomSpan ⟨7833,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7833,by decide⟩ = (⟨139206777,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7833,by decide⟩ = (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7833_0_0j0
  · exact n7833_0_0j1
  · exact n7833_0_0j2
  · exact n7833_0_0j3
  · exact n7833_0_0j4
  · exact n7833_0_0j5
  · exact n7833_0_0j6
  · exact n7833_0_0j7
  · exact n7833_0_0j8
  · exact n7833_0_0j9
  · exact n7833_0_0j10
private theorem n7834_0_0j0 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t0
private theorem n7834_0_0j1 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t1
private theorem n7834_0_0j2 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t2
private theorem n7834_0_0j3 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t3
private theorem n7834_0_0j5 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t5
private theorem n7834_0_0j6 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7834_0_0v (fun _ => activeSpan132) n7834_0_0t6
private theorem n7834_0_0j7 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t7
private theorem n7834_0_0j8 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t8
private theorem n7834_0_0j9 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7834_0_0v (by simp) n7834_0_0t9
private theorem n7834_0_0j4 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7834_valid endpointValue7835_valid endpointPass7834_4
private theorem n7834_0_0j10 : SpanFeatureComponent (atomOwner ⟨7834,by decide⟩) 132 (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) (⟨93966977,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7834_valid endpointValue7835_valid endpointPass7834_10
theorem atomReplay7834 : Numerics.SpanFeatureBounds (atomOwner ⟨7834,by decide⟩) (atomSpan ⟨7834,by decide⟩) (atomLeft ⟨7834,by decide⟩) (atomRight ⟨7834,by decide⟩) := by
  have hs : atomSpan ⟨7834,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7834,by decide⟩ = (⟨30069048653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7834,by decide⟩ = (⟨93966977,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7834_0_0j0
  · exact n7834_0_0j1
  · exact n7834_0_0j2
  · exact n7834_0_0j3
  · exact n7834_0_0j4
  · exact n7834_0_0j5
  · exact n7834_0_0j6
  · exact n7834_0_0j7
  · exact n7834_0_0j8
  · exact n7834_0_0j9
  · exact n7834_0_0j10
private theorem n7835_0_0j0 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t0
private theorem n7835_0_0j1 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t1
private theorem n7835_0_0j2 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t2
private theorem n7835_0_0j3 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t3
private theorem n7835_0_0j5 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t5
private theorem n7835_0_0j6 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7835_0_0v (fun _ => activeSpan132) n7835_0_0t6
private theorem n7835_0_0j7 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t7
private theorem n7835_0_0j8 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t8
private theorem n7835_0_0j9 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7835_0_0v (by simp) n7835_0_0t9
private theorem n7835_0_0j4 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7835_valid endpointValue7836_valid endpointPass7835_4
private theorem n7835_0_0j10 : SpanFeatureComponent (atomOwner ⟨7835,by decide⟩) 132 (⟨93966977,141557760,by decide,by decide⟩ : ℚ) (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7835_valid endpointValue7836_valid endpointPass7835_10
theorem atomReplay7835 : Numerics.SpanFeatureBounds (atomOwner ⟨7835,by decide⟩) (atomSpan ⟨7835,by decide⟩) (atomLeft ⟨7835,by decide⟩) (atomRight ⟨7835,by decide⟩) := by
  have hs : atomSpan ⟨7835,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7835,by decide⟩ = (⟨93966977,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7835,by decide⟩ = (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7835_0_0j0
  · exact n7835_0_0j1
  · exact n7835_0_0j2
  · exact n7835_0_0j3
  · exact n7835_0_0j4
  · exact n7835_0_0j5
  · exact n7835_0_0j6
  · exact n7835_0_0j7
  · exact n7835_0_0j8
  · exact n7835_0_0j9
  · exact n7835_0_0j10
private theorem n7836_0_0j0 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t0
private theorem n7836_0_0j1 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t1
private theorem n7836_0_0j2 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t2
private theorem n7836_0_0j3 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t3
private theorem n7836_0_0j5 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t5
private theorem n7836_0_0j6 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7836_0_0v (fun _ => activeSpan132) n7836_0_0t6
private theorem n7836_0_0j7 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t7
private theorem n7836_0_0j8 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t8
private theorem n7836_0_0j9 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7836_0_0v (by simp) n7836_0_0t9
private theorem n7836_0_0j4 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7836_valid endpointValue7837_valid endpointPass7836_4
private theorem n7836_0_0j10 : SpanFeatureComponent (atomOwner ⟨7836,by decide⟩) 132 (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7836_valid endpointValue7837_valid endpointPass7836_10
theorem atomReplay7836 : Numerics.SpanFeatureBounds (atomOwner ⟨7836,by decide⟩) (atomSpan ⟨7836,by decide⟩) (atomLeft ⟨7836,by decide⟩) (atomRight ⟨7836,by decide⟩) := by
  have hs : atomSpan ⟨7836,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7836,by decide⟩ = (⟨1113696881,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7836,by decide⟩ = (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7836_0_0j0
  · exact n7836_0_0j1
  · exact n7836_0_0j2
  · exact n7836_0_0j3
  · exact n7836_0_0j4
  · exact n7836_0_0j5
  · exact n7836_0_0j6
  · exact n7836_0_0j7
  · exact n7836_0_0j8
  · exact n7836_0_0j9
  · exact n7836_0_0j10
private theorem n7837_0_0j0 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t0
private theorem n7837_0_0j1 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t1
private theorem n7837_0_0j2 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t2
private theorem n7837_0_0j3 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t3
private theorem n7837_0_0j5 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t5
private theorem n7837_0_0j6 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7837_0_0v (fun _ => activeSpan132) n7837_0_0t6
private theorem n7837_0_0j7 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t7
private theorem n7837_0_0j8 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t8
private theorem n7837_0_0j9 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7837_0_0v (by simp) n7837_0_0t9
private theorem n7837_0_0j4 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7837_valid endpointValue7838_valid endpointPass7837_4
private theorem n7837_0_0j10 : SpanFeatureComponent (atomOwner ⟨7837,by decide⟩) 132 (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7837_valid endpointValue7838_valid endpointPass7837_10
theorem atomReplay7837 : Numerics.SpanFeatureBounds (atomOwner ⟨7837,by decide⟩) (atomSpan ⟨7837,by decide⟩) (atomLeft ⟨7837,by decide⟩) (atomRight ⟨7837,by decide⟩) := by
  have hs : atomSpan ⟨7837,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7837,by decide⟩ = (⟨3758774761,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7837,by decide⟩ = (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7837_0_0j0
  · exact n7837_0_0j1
  · exact n7837_0_0j2
  · exact n7837_0_0j3
  · exact n7837_0_0j4
  · exact n7837_0_0j5
  · exact n7837_0_0j6
  · exact n7837_0_0j7
  · exact n7837_0_0j8
  · exact n7837_0_0j9
  · exact n7837_0_0j10
private theorem n7838_0_0j0 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t0
private theorem n7838_0_0j1 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t1
private theorem n7838_0_0j2 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t2
private theorem n7838_0_0j3 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t3
private theorem n7838_0_0j5 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t5
private theorem n7838_0_0j6 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7838_0_0v (fun _ => activeSpan132) n7838_0_0t6
private theorem n7838_0_0j7 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t7
private theorem n7838_0_0j8 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t8
private theorem n7838_0_0j9 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7838_0_0v (by simp) n7838_0_0t9
private theorem n7838_0_0j4 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7838_valid endpointValue7839_valid endpointPass7838_4
private theorem n7838_0_0j10 : SpanFeatureComponent (atomOwner ⟨7838,by decide⟩) 132 (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) (⟨271909,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7838_valid endpointValue7839_valid endpointPass7838_10
theorem atomReplay7838 : Numerics.SpanFeatureBounds (atomOwner ⟨7838,by decide⟩) (atomSpan ⟨7838,by decide⟩) (atomLeft ⟨7838,by decide⟩) (atomRight ⟨7838,by decide⟩) := by
  have hs : atomSpan ⟨7838,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7838,by decide⟩ = (⟨30070579537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7838,by decide⟩ = (⟨271909,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7838_0_0j0
  · exact n7838_0_0j1
  · exact n7838_0_0j2
  · exact n7838_0_0j3
  · exact n7838_0_0j4
  · exact n7838_0_0j5
  · exact n7838_0_0j6
  · exact n7838_0_0j7
  · exact n7838_0_0j8
  · exact n7838_0_0j9
  · exact n7838_0_0j10
private theorem n7839_0_0j0 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t0
private theorem n7839_0_0j1 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t1
private theorem n7839_0_0j2 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t2
private theorem n7839_0_0j3 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t3
private theorem n7839_0_0j5 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t5
private theorem n7839_0_0j6 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7839_0_0v (fun _ => activeSpan132) n7839_0_0t6
private theorem n7839_0_0j7 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t7
private theorem n7839_0_0j8 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t8
private theorem n7839_0_0j9 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7839_0_0v (by simp) n7839_0_0t9
private theorem n7839_0_0j4 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7839_valid endpointValue7840_valid endpointPass7839_4
private theorem n7839_0_0j10 : SpanFeatureComponent (atomOwner ⟨7839,by decide⟩) 132 (⟨271909,409600,by decide,by decide⟩ : ℚ) (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7839_valid endpointValue7840_valid endpointPass7839_10
theorem atomReplay7839 : Numerics.SpanFeatureBounds (atomOwner ⟨7839,by decide⟩) (atomSpan ⟨7839,by decide⟩) (atomLeft ⟨7839,by decide⟩) (atomRight ⟨7839,by decide⟩) := by
  have hs : atomSpan ⟨7839,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7839,by decide⟩ = (⟨271909,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7839,by decide⟩ = (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7839_0_0j0
  · exact n7839_0_0j1
  · exact n7839_0_0j2
  · exact n7839_0_0j3
  · exact n7839_0_0j4
  · exact n7839_0_0j5
  · exact n7839_0_0j6
  · exact n7839_0_0j7
  · exact n7839_0_0j8
  · exact n7839_0_0j9
  · exact n7839_0_0j10

theorem replayPart244 : CoversIndices AtomReplayed 7808 7840 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7808 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7808
  · intro h
    exact atomReplay7809
  · intro h
    exact atomReplay7810
  · intro h
    exact atomReplay7811
  · intro h
    exact atomReplay7812
  · intro h
    exact atomReplay7813
  · intro h
    exact atomReplay7814
  · intro h
    exact atomReplay7815
  · intro h
    exact atomReplay7816
  · intro h
    exact atomReplay7817
  · intro h
    exact atomReplay7818
  · intro h
    exact atomReplay7819
  · intro h
    exact atomReplay7820
  · intro h
    exact atomReplay7821
  · intro h
    exact atomReplay7822
  · intro h
    exact atomReplay7823
  · intro h
    exact atomReplay7824
  · intro h
    exact atomReplay7825
  · intro h
    exact atomReplay7826
  · intro h
    exact atomReplay7827
  · intro h
    exact atomReplay7828
  · intro h
    exact atomReplay7829
  · intro h
    exact atomReplay7830
  · intro h
    exact atomReplay7831
  · intro h
    exact atomReplay7832
  · intro h
    exact atomReplay7833
  · intro h
    exact atomReplay7834
  · intro h
    exact atomReplay7835
  · intro h
    exact atomReplay7836
  · intro h
    exact atomReplay7837
  · intro h
    exact atomReplay7838
  · intro h
    exact atomReplay7839
end Frankl.CertificateFeature
