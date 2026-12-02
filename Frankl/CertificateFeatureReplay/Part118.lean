import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part118
import Frankl.CertificateFeatureReplay.Part116
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3776_0_0j0 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t0
private theorem n3776_0_0j1 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t1
private theorem n3776_0_0j2 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t2
private theorem n3776_0_0j3 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t3
private theorem n3776_0_0j5 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t5
private theorem n3776_0_0j6 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3776_0_0v (fun _ => activeSpan126) n3776_0_0t6
private theorem n3776_0_0j7 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t7
private theorem n3776_0_0j8 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t8
private theorem n3776_0_0j9 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3776_0_0v (by simp) n3776_0_0t9
private theorem n3776_0_0j4 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3776_valid endpointValue3777_valid endpointPass3776_4
private theorem n3776_0_0j10 : SpanFeatureComponent (atomOwner ⟨3776,by decide⟩) 126 (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) (⟨2068861,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3776_valid endpointValue3777_valid endpointPass3776_10
theorem atomReplay3776 : Numerics.SpanFeatureBounds (atomOwner ⟨3776,by decide⟩) (atomSpan ⟨3776,by decide⟩) (atomLeft ⟨3776,by decide⟩) (atomRight ⟨3776,by decide⟩) := by
  have hs : atomSpan ⟨3776,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3776,by decide⟩ = (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3776,by decide⟩ = (⟨2068861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3776_0_0j0
  · exact n3776_0_0j1
  · exact n3776_0_0j2
  · exact n3776_0_0j3
  · exact n3776_0_0j4
  · exact n3776_0_0j5
  · exact n3776_0_0j6
  · exact n3776_0_0j7
  · exact n3776_0_0j8
  · exact n3776_0_0j9
  · exact n3776_0_0j10
private theorem n3777_0_0j0 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t0
private theorem n3777_0_0j1 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t1
private theorem n3777_0_0j2 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t2
private theorem n3777_0_0j3 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t3
private theorem n3777_0_0j5 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t5
private theorem n3777_0_0j6 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3777_0_0v (fun _ => activeSpan126) n3777_0_0t6
private theorem n3777_0_0j7 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t7
private theorem n3777_0_0j8 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t8
private theorem n3777_0_0j9 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3777_0_0v (by simp) n3777_0_0t9
private theorem n3777_0_0j4 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3777_valid endpointValue3778_valid endpointPass3777_4
private theorem n3777_0_0j10 : SpanFeatureComponent (atomOwner ⟨3777,by decide⟩) 126 (⟨2068861,3276800,by decide,by decide⟩ : ℚ) (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3777_valid endpointValue3778_valid endpointPass3777_10
theorem atomReplay3777 : Numerics.SpanFeatureBounds (atomOwner ⟨3777,by decide⟩) (atomSpan ⟨3777,by decide⟩) (atomLeft ⟨3777,by decide⟩) (atomRight ⟨3777,by decide⟩) := by
  have hs : atomSpan ⟨3777,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3777,by decide⟩ = (⟨2068861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3777,by decide⟩ = (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3777_0_0j0
  · exact n3777_0_0j1
  · exact n3777_0_0j2
  · exact n3777_0_0j3
  · exact n3777_0_0j4
  · exact n3777_0_0j5
  · exact n3777_0_0j6
  · exact n3777_0_0j7
  · exact n3777_0_0j8
  · exact n3777_0_0j9
  · exact n3777_0_0j10
private theorem n3778_0_0j0 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t0
private theorem n3778_0_0j1 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t1
private theorem n3778_0_0j2 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t2
private theorem n3778_0_0j3 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t3
private theorem n3778_0_0j5 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t5
private theorem n3778_0_0j6 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3778_0_0v (fun _ => activeSpan126) n3778_0_0t6
private theorem n3778_0_0j7 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t7
private theorem n3778_0_0j8 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t8
private theorem n3778_0_0j9 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3778_0_0v (by simp) n3778_0_0t9
private theorem n3778_0_0j4 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3778_valid endpointValue3779_valid endpointPass3778_4
private theorem n3778_0_0j10 : SpanFeatureComponent (atomOwner ⟨3778,by decide⟩) 126 (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3778_valid endpointValue3779_valid endpointPass3778_10
theorem atomReplay3778 : Numerics.SpanFeatureBounds (atomOwner ⟨3778,by decide⟩) (atomSpan ⟨3778,by decide⟩) (atomLeft ⟨3778,by decide⟩) (atomRight ⟨3778,by decide⟩) := by
  have hs : atomSpan ⟨3778,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3778,by decide⟩ = (⟨28600333991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3778,by decide⟩ = (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3778_0_0j0
  · exact n3778_0_0j1
  · exact n3778_0_0j2
  · exact n3778_0_0j3
  · exact n3778_0_0j4
  · exact n3778_0_0j5
  · exact n3778_0_0j6
  · exact n3778_0_0j7
  · exact n3778_0_0j8
  · exact n3778_0_0j9
  · exact n3778_0_0j10
private theorem n3779_0_0j0 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t0
private theorem n3779_0_0j1 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t1
private theorem n3779_0_0j2 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t2
private theorem n3779_0_0j3 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t3
private theorem n3779_0_0j5 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t5
private theorem n3779_0_0j6 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3779_0_0v (fun _ => activeSpan126) n3779_0_0t6
private theorem n3779_0_0j7 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t7
private theorem n3779_0_0j8 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t8
private theorem n3779_0_0j9 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3779_0_0v (by simp) n3779_0_0t9
private theorem n3779_0_0j4 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3779_valid endpointValue3780_valid endpointPass3779_4
private theorem n3779_0_0j10 : SpanFeatureComponent (atomOwner ⟨3779,by decide⟩) 126 (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3779_valid endpointValue3780_valid endpointPass3779_10
theorem atomReplay3779 : Numerics.SpanFeatureBounds (atomOwner ⟨3779,by decide⟩) (atomSpan ⟨3779,by decide⟩) (atomLeft ⟨3779,by decide⟩) (atomRight ⟨3779,by decide⟩) := by
  have hs : atomSpan ⟨3779,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3779,by decide⟩ = (⟨3575091779,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3779,by decide⟩ = (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3779_0_0j0
  · exact n3779_0_0j1
  · exact n3779_0_0j2
  · exact n3779_0_0j3
  · exact n3779_0_0j4
  · exact n3779_0_0j5
  · exact n3779_0_0j6
  · exact n3779_0_0j7
  · exact n3779_0_0j8
  · exact n3779_0_0j9
  · exact n3779_0_0j10
private theorem n3780_0_0j0 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t0
private theorem n3780_0_0j1 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t1
private theorem n3780_0_0j2 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t2
private theorem n3780_0_0j3 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t3
private theorem n3780_0_0j5 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t5
private theorem n3780_0_0j6 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3780_0_0v (fun _ => activeSpan126) n3780_0_0t6
private theorem n3780_0_0j7 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t7
private theorem n3780_0_0j8 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t8
private theorem n3780_0_0j9 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3780_0_0v (by simp) n3780_0_0t9
private theorem n3780_0_0j4 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3780_valid endpointValue3781_valid endpointPass3780_4
private theorem n3780_0_0j10 : SpanFeatureComponent (atomOwner ⟨3780,by decide⟩) 126 (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) (⟨446899013,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3780_valid endpointValue3781_valid endpointPass3780_10
theorem atomReplay3780 : Numerics.SpanFeatureBounds (atomOwner ⟨3780,by decide⟩) (atomSpan ⟨3780,by decide⟩) (atomLeft ⟨3780,by decide⟩) (atomRight ⟨3780,by decide⟩) := by
  have hs : atomSpan ⟨3780,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3780,by decide⟩ = (⟨1059301303,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3780,by decide⟩ = (⟨446899013,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3780_0_0j0
  · exact n3780_0_0j1
  · exact n3780_0_0j2
  · exact n3780_0_0j3
  · exact n3780_0_0j4
  · exact n3780_0_0j5
  · exact n3780_0_0j6
  · exact n3780_0_0j7
  · exact n3780_0_0j8
  · exact n3780_0_0j9
  · exact n3780_0_0j10
private theorem n3781_0_0j0 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t0
private theorem n3781_0_0j1 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t1
private theorem n3781_0_0j2 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t2
private theorem n3781_0_0j3 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t3
private theorem n3781_0_0j5 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t5
private theorem n3781_0_0j6 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3781_0_0v (fun _ => activeSpan126) n3781_0_0t6
private theorem n3781_0_0j7 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t7
private theorem n3781_0_0j8 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t8
private theorem n3781_0_0j9 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3781_0_0v (by simp) n3781_0_0t9
private theorem n3781_0_0j4 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3781_valid endpointValue3782_valid endpointPass3781_4
private theorem n3781_0_0j10 : SpanFeatureComponent (atomOwner ⟨3781,by decide⟩) 126 (⟨446899013,707788800,by decide,by decide⟩ : ℚ) (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3781_valid endpointValue3782_valid endpointPass3781_10
theorem atomReplay3781 : Numerics.SpanFeatureBounds (atomOwner ⟨3781,by decide⟩) (atomSpan ⟨3781,by decide⟩) (atomLeft ⟨3781,by decide⟩) (atomRight ⟨3781,by decide⟩) := by
  have hs : atomSpan ⟨3781,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3781,by decide⟩ = (⟨446899013,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3781,by decide⟩ = (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3781_0_0j0
  · exact n3781_0_0j1
  · exact n3781_0_0j2
  · exact n3781_0_0j3
  · exact n3781_0_0j4
  · exact n3781_0_0j5
  · exact n3781_0_0j6
  · exact n3781_0_0j7
  · exact n3781_0_0j8
  · exact n3781_0_0j9
  · exact n3781_0_0j10
private theorem n3782_0_0j0 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t0
private theorem n3782_0_0j1 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t1
private theorem n3782_0_0j2 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t2
private theorem n3782_0_0j3 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t3
private theorem n3782_0_0j5 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t5
private theorem n3782_0_0j6 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3782_0_0v (fun _ => activeSpan126) n3782_0_0t6
private theorem n3782_0_0j7 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t7
private theorem n3782_0_0j8 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t8
private theorem n3782_0_0j9 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3782_0_0v (by simp) n3782_0_0t9
private theorem n3782_0_0j4 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3782_valid endpointValue3783_valid endpointPass3782_4
private theorem n3782_0_0j10 : SpanFeatureComponent (atomOwner ⟨3782,by decide⟩) 126 (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) (⟨132418251,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3782_valid endpointValue3783_valid endpointPass3782_10
theorem atomReplay3782 : Numerics.SpanFeatureBounds (atomOwner ⟨3782,by decide⟩) (atomSpan ⟨3782,by decide⟩) (atomLeft ⟨3782,by decide⟩) (atomRight ⟨3782,by decide⟩) := by
  have hs : atomSpan ⟨3782,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3782,by decide⟩ = (⟨28601939179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3782,by decide⟩ = (⟨132418251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3782_0_0j0
  · exact n3782_0_0j1
  · exact n3782_0_0j2
  · exact n3782_0_0j3
  · exact n3782_0_0j4
  · exact n3782_0_0j5
  · exact n3782_0_0j6
  · exact n3782_0_0j7
  · exact n3782_0_0j8
  · exact n3782_0_0j9
  · exact n3782_0_0j10
private theorem n3783_0_0j0 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t0
private theorem n3783_0_0j1 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t1
private theorem n3783_0_0j2 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t2
private theorem n3783_0_0j3 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t3
private theorem n3783_0_0j5 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t5
private theorem n3783_0_0j6 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3783_0_0v (fun _ => activeSpan126) n3783_0_0t6
private theorem n3783_0_0j7 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t7
private theorem n3783_0_0j8 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t8
private theorem n3783_0_0j9 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3783_0_0v (by simp) n3783_0_0t9
private theorem n3783_0_0j4 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3783_valid endpointValue3784_valid endpointPass3783_4
private theorem n3783_0_0j10 : SpanFeatureComponent (atomOwner ⟨3783,by decide⟩) 126 (⟨132418251,209715200,by decide,by decide⟩ : ℚ) (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3783_valid endpointValue3784_valid endpointPass3783_10
theorem atomReplay3783 : Numerics.SpanFeatureBounds (atomOwner ⟨3783,by decide⟩) (atomSpan ⟨3783,by decide⟩) (atomLeft ⟨3783,by decide⟩) (atomRight ⟨3783,by decide⟩) := by
  have hs : atomSpan ⟨3783,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3783,by decide⟩ = (⟨132418251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3783,by decide⟩ = (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3783_0_0j0
  · exact n3783_0_0j1
  · exact n3783_0_0j2
  · exact n3783_0_0j3
  · exact n3783_0_0j4
  · exact n3783_0_0j5
  · exact n3783_0_0j6
  · exact n3783_0_0j7
  · exact n3783_0_0j8
  · exact n3783_0_0j9
  · exact n3783_0_0j10
private theorem n3784_0_0j0 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t0
private theorem n3784_0_0j1 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t1
private theorem n3784_0_0j2 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t2
private theorem n3784_0_0j3 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t3
private theorem n3784_0_0j5 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t5
private theorem n3784_0_0j6 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3784_0_0v (fun _ => activeSpan126) n3784_0_0t6
private theorem n3784_0_0j7 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t7
private theorem n3784_0_0j8 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t8
private theorem n3784_0_0j9 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3784_0_0v (by simp) n3784_0_0t9
private theorem n3784_0_0j4 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3784_valid endpointValue3785_valid endpointPass3784_4
private theorem n3784_0_0j10 : SpanFeatureComponent (atomOwner ⟨3784,by decide⟩) 126 (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) (⟨6983191,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3784_valid endpointValue3785_valid endpointPass3784_10
theorem atomReplay3784 : Numerics.SpanFeatureBounds (atomOwner ⟨3784,by decide⟩) (atomSpan ⟨3784,by decide⟩) (atomLeft ⟨3784,by decide⟩) (atomRight ⟨3784,by decide⟩) := by
  have hs : atomSpan ⟨3784,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3784,by decide⟩ = (⟨28602745937,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3784,by decide⟩ = (⟨6983191,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3784_0_0j0
  · exact n3784_0_0j1
  · exact n3784_0_0j2
  · exact n3784_0_0j3
  · exact n3784_0_0j4
  · exact n3784_0_0j5
  · exact n3784_0_0j6
  · exact n3784_0_0j7
  · exact n3784_0_0j8
  · exact n3784_0_0j9
  · exact n3784_0_0j10
private theorem n3785_0_0j0 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t0
private theorem n3785_0_0j1 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t1
private theorem n3785_0_0j2 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t2
private theorem n3785_0_0j3 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t3
private theorem n3785_0_0j5 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t5
private theorem n3785_0_0j6 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3785_0_0v (fun _ => activeSpan126) n3785_0_0t6
private theorem n3785_0_0j7 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t7
private theorem n3785_0_0j8 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t8
private theorem n3785_0_0j9 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3785_0_0v (by simp) n3785_0_0t9
private theorem n3785_0_0j4 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3785_valid endpointValue3786_valid endpointPass3785_4
private theorem n3785_0_0j10 : SpanFeatureComponent (atomOwner ⟨3785,by decide⟩) 126 (⟨6983191,11059200,by decide,by decide⟩ : ℚ) (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3785_valid endpointValue3786_valid endpointPass3785_10
theorem atomReplay3785 : Numerics.SpanFeatureBounds (atomOwner ⟨3785,by decide⟩) (atomSpan ⟨3785,by decide⟩) (atomLeft ⟨3785,by decide⟩) (atomRight ⟨3785,by decide⟩) := by
  have hs : atomSpan ⟨3785,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3785,by decide⟩ = (⟨6983191,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3785,by decide⟩ = (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3785_0_0j0
  · exact n3785_0_0j1
  · exact n3785_0_0j2
  · exact n3785_0_0j3
  · exact n3785_0_0j4
  · exact n3785_0_0j5
  · exact n3785_0_0j6
  · exact n3785_0_0j7
  · exact n3785_0_0j8
  · exact n3785_0_0j9
  · exact n3785_0_0j10
private theorem n3786_0_0j0 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t0
private theorem n3786_0_0j1 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t1
private theorem n3786_0_0j2 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t2
private theorem n3786_0_0j3 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t3
private theorem n3786_0_0j5 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t5
private theorem n3786_0_0j6 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3786_0_0v (fun _ => activeSpan126) n3786_0_0t6
private theorem n3786_0_0j7 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t7
private theorem n3786_0_0j8 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t8
private theorem n3786_0_0j9 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3786_0_0v (by simp) n3786_0_0t9
private theorem n3786_0_0j4 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3786_valid endpointValue3787_valid endpointPass3786_4
private theorem n3786_0_0j10 : SpanFeatureComponent (atomOwner ⟨3786,by decide⟩) 126 (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3786_valid endpointValue3787_valid endpointPass3786_10
theorem atomReplay3786 : Numerics.SpanFeatureBounds (atomOwner ⟨3786,by decide⟩) (atomSpan ⟨3786,by decide⟩) (atomLeft ⟨3786,by decide⟩) (atomRight ⟨3786,by decide⟩) := by
  have hs : atomSpan ⟨3786,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3786,by decide⟩ = (⟨1059390941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3786,by decide⟩ = (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3786_0_0j0
  · exact n3786_0_0j1
  · exact n3786_0_0j2
  · exact n3786_0_0j3
  · exact n3786_0_0j4
  · exact n3786_0_0j5
  · exact n3786_0_0j6
  · exact n3786_0_0j7
  · exact n3786_0_0j8
  · exact n3786_0_0j9
  · exact n3786_0_0j10
private theorem n3787_0_0j0 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t0
private theorem n3787_0_0j1 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t1
private theorem n3787_0_0j2 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t2
private theorem n3787_0_0j3 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t3
private theorem n3787_0_0j5 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t5
private theorem n3787_0_0j6 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3787_0_0v (fun _ => activeSpan126) n3787_0_0t6
private theorem n3787_0_0j7 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t7
private theorem n3787_0_0j8 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t8
private theorem n3787_0_0j9 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3787_0_0v (by simp) n3787_0_0t9
private theorem n3787_0_0j4 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3787_valid endpointValue3788_valid endpointPass3787_4
private theorem n3787_0_0j10 : SpanFeatureComponent (atomOwner ⟨3787,by decide⟩) 126 (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3787_valid endpointValue3788_valid endpointPass3787_10
theorem atomReplay3787 : Numerics.SpanFeatureBounds (atomOwner ⟨3787,by decide⟩) (atomSpan ⟨3787,by decide⟩) (atomLeft ⟨3787,by decide⟩) (atomRight ⟨3787,by decide⟩) := by
  have hs : atomSpan ⟨3787,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3787,by decide⟩ = (⟨3575495143,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3787,by decide⟩ = (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3787_0_0j0
  · exact n3787_0_0j1
  · exact n3787_0_0j2
  · exact n3787_0_0j3
  · exact n3787_0_0j4
  · exact n3787_0_0j5
  · exact n3787_0_0j6
  · exact n3787_0_0j7
  · exact n3787_0_0j8
  · exact n3787_0_0j9
  · exact n3787_0_0j10
private theorem n3788_0_0j0 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t0
private theorem n3788_0_0j1 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t1
private theorem n3788_0_0j2 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t2
private theorem n3788_0_0j3 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t3
private theorem n3788_0_0j5 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t5
private theorem n3788_0_0j6 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3788_0_0v (fun _ => activeSpan126) n3788_0_0t6
private theorem n3788_0_0j7 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t7
private theorem n3788_0_0j8 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t8
private theorem n3788_0_0j9 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3788_0_0v (by simp) n3788_0_0t9
private theorem n3788_0_0j4 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3788_valid endpointValue3789_valid endpointPass3788_4
private theorem n3788_0_0j10 : SpanFeatureComponent (atomOwner ⟨3788,by decide⟩) 126 (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) (⟨16553689,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3788_valid endpointValue3789_valid endpointPass3788_10
theorem atomReplay3788 : Numerics.SpanFeatureBounds (atomOwner ⟨3788,by decide⟩) (atomSpan ⟨3788,by decide⟩) (atomLeft ⟨3788,by decide⟩) (atomRight ⟨3788,by decide⟩) := by
  have hs : atomSpan ⟨3788,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3788,by decide⟩ = (⟨28604367541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3788,by decide⟩ = (⟨16553689,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3788_0_0j0
  · exact n3788_0_0j1
  · exact n3788_0_0j2
  · exact n3788_0_0j3
  · exact n3788_0_0j4
  · exact n3788_0_0j5
  · exact n3788_0_0j6
  · exact n3788_0_0j7
  · exact n3788_0_0j8
  · exact n3788_0_0j9
  · exact n3788_0_0j10
private theorem n3789_0_0j0 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t0
private theorem n3789_0_0j1 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t1
private theorem n3789_0_0j2 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t2
private theorem n3789_0_0j3 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t3
private theorem n3789_0_0j5 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t5
private theorem n3789_0_0j6 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3789_0_0v (fun _ => activeSpan126) n3789_0_0t6
private theorem n3789_0_0j7 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t7
private theorem n3789_0_0j8 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t8
private theorem n3789_0_0j9 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3789_0_0v (by simp) n3789_0_0t9
private theorem n3789_0_0j4 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3789_valid endpointValue3790_valid endpointPass3789_4
private theorem n3789_0_0j10 : SpanFeatureComponent (atomOwner ⟨3789,by decide⟩) 126 (⟨16553689,26214400,by decide,by decide⟩ : ℚ) (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3789_valid endpointValue3790_valid endpointPass3789_10
theorem atomReplay3789 : Numerics.SpanFeatureBounds (atomOwner ⟨3789,by decide⟩) (atomSpan ⟨3789,by decide⟩) (atomLeft ⟨3789,by decide⟩) (atomRight ⟨3789,by decide⟩) := by
  have hs : atomSpan ⟨3789,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3789,by decide⟩ = (⟨16553689,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3789,by decide⟩ = (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3789_0_0j0
  · exact n3789_0_0j1
  · exact n3789_0_0j2
  · exact n3789_0_0j3
  · exact n3789_0_0j4
  · exact n3789_0_0j5
  · exact n3789_0_0j6
  · exact n3789_0_0j7
  · exact n3789_0_0j8
  · exact n3789_0_0j9
  · exact n3789_0_0j10
private theorem n3790_0_0j0 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t0
private theorem n3790_0_0j1 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t1
private theorem n3790_0_0j2 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t2
private theorem n3790_0_0j3 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t3
private theorem n3790_0_0j5 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t5
private theorem n3790_0_0j6 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3790_0_0v (fun _ => activeSpan126) n3790_0_0t6
private theorem n3790_0_0j7 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t7
private theorem n3790_0_0j8 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t8
private theorem n3790_0_0j9 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3790_0_0v (by simp) n3790_0_0t9
private theorem n3790_0_0j4 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3790_valid endpointValue3791_valid endpointPass3790_4
private theorem n3790_0_0j10 : SpanFeatureComponent (atomOwner ⟨3790,by decide⟩) 126 (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3790_valid endpointValue3791_valid endpointPass3790_10
theorem atomReplay3790 : Numerics.SpanFeatureBounds (atomOwner ⟨3790,by decide⟩) (atomSpan ⟨3790,by decide⟩) (atomLeft ⟨3790,by decide⟩) (atomRight ⟨3790,by decide⟩) := by
  have hs : atomSpan ⟨3790,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3790,by decide⟩ = (⟨28605182291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3790,by decide⟩ = (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3790_0_0j0
  · exact n3790_0_0j1
  · exact n3790_0_0j2
  · exact n3790_0_0j3
  · exact n3790_0_0j4
  · exact n3790_0_0j5
  · exact n3790_0_0j6
  · exact n3790_0_0j7
  · exact n3790_0_0j8
  · exact n3790_0_0j9
  · exact n3790_0_0j10
private theorem n3791_0_0j0 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t0
private theorem n3791_0_0j1 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t1
private theorem n3791_0_0j2 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t2
private theorem n3791_0_0j3 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t3
private theorem n3791_0_0j5 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t5
private theorem n3791_0_0j6 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3791_0_0v (fun _ => activeSpan126) n3791_0_0t6
private theorem n3791_0_0j7 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t7
private theorem n3791_0_0j8 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t8
private theorem n3791_0_0j9 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3791_0_0v (by simp) n3791_0_0t9
private theorem n3791_0_0j4 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3791_valid endpointValue3792_valid endpointPass3791_4
private theorem n3791_0_0j10 : SpanFeatureComponent (atomOwner ⟨3791,by decide⟩) 126 (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3791_valid endpointValue3792_valid endpointPass3791_10
theorem atomReplay3791 : Numerics.SpanFeatureBounds (atomOwner ⟨3791,by decide⟩) (atomSpan ⟨3791,by decide⟩) (atomLeft ⟨3791,by decide⟩) (atomRight ⟨3791,by decide⟩) := by
  have hs : atomSpan ⟨3791,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3791,by decide⟩ = (⟨3575698829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3791,by decide⟩ = (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3791_0_0j0
  · exact n3791_0_0j1
  · exact n3791_0_0j2
  · exact n3791_0_0j3
  · exact n3791_0_0j4
  · exact n3791_0_0j5
  · exact n3791_0_0j6
  · exact n3791_0_0j7
  · exact n3791_0_0j8
  · exact n3791_0_0j9
  · exact n3791_0_0j10
private theorem n3792_0_0j0 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t0
private theorem n3792_0_0j1 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t1
private theorem n3792_0_0j2 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t2
private theorem n3792_0_0j3 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t3
private theorem n3792_0_0j5 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t5
private theorem n3792_0_0j6 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3792_0_0v (fun _ => activeSpan126) n3792_0_0t6
private theorem n3792_0_0j7 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t7
private theorem n3792_0_0j8 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t8
private theorem n3792_0_0j9 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3792_0_0v (by simp) n3792_0_0t9
private theorem n3792_0_0j4 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3792_valid endpointValue3793_valid endpointPass3792_4
private theorem n3792_0_0j10 : SpanFeatureComponent (atomOwner ⟨3792,by decide⟩) 126 (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) (⟨55871893,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3792_valid endpointValue3793_valid endpointPass3792_10
theorem atomReplay3792 : Numerics.SpanFeatureBounds (atomOwner ⟨3792,by decide⟩) (atomSpan ⟨3792,by decide⟩) (atomLeft ⟨3792,by decide⟩) (atomRight ⟨3792,by decide⟩) := by
  have hs : atomSpan ⟨3792,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3792,by decide⟩ = (⟨1059481467,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3792,by decide⟩ = (⟨55871893,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3792_0_0j0
  · exact n3792_0_0j1
  · exact n3792_0_0j2
  · exact n3792_0_0j3
  · exact n3792_0_0j4
  · exact n3792_0_0j5
  · exact n3792_0_0j6
  · exact n3792_0_0j7
  · exact n3792_0_0j8
  · exact n3792_0_0j9
  · exact n3792_0_0j10
private theorem n3793_0_0j0 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t0
private theorem n3793_0_0j1 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t1
private theorem n3793_0_0j2 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t2
private theorem n3793_0_0j3 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t3
private theorem n3793_0_0j5 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t5
private theorem n3793_0_0j6 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3793_0_0v (fun _ => activeSpan126) n3793_0_0t6
private theorem n3793_0_0j7 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t7
private theorem n3793_0_0j8 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t8
private theorem n3793_0_0j9 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3793_0_0v (by simp) n3793_0_0t9
private theorem n3793_0_0j4 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3793_valid endpointValue3794_valid endpointPass3793_4
private theorem n3793_0_0j10 : SpanFeatureComponent (atomOwner ⟨3793,by decide⟩) 126 (⟨55871893,88473600,by decide,by decide⟩ : ℚ) (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3793_valid endpointValue3794_valid endpointPass3793_10
theorem atomReplay3793 : Numerics.SpanFeatureBounds (atomOwner ⟨3793,by decide⟩) (atomSpan ⟨3793,by decide⟩) (atomLeft ⟨3793,by decide⟩) (atomRight ⟨3793,by decide⟩) := by
  have hs : atomSpan ⟨3793,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3793,by decide⟩ = (⟨55871893,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3793,by decide⟩ = (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3793_0_0j0
  · exact n3793_0_0j1
  · exact n3793_0_0j2
  · exact n3793_0_0j3
  · exact n3793_0_0j4
  · exact n3793_0_0j5
  · exact n3793_0_0j6
  · exact n3793_0_0j7
  · exact n3793_0_0j8
  · exact n3793_0_0j9
  · exact n3793_0_0j10
private theorem n3794_0_0j0 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t0
private theorem n3794_0_0j1 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t1
private theorem n3794_0_0j2 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t2
private theorem n3794_0_0j3 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t3
private theorem n3794_0_0j5 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t5
private theorem n3794_0_0j6 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3794_0_0v (fun _ => activeSpan126) n3794_0_0t6
private theorem n3794_0_0j7 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t7
private theorem n3794_0_0j8 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t8
private theorem n3794_0_0j9 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3794_0_0v (by simp) n3794_0_0t9
private theorem n3794_0_0j4 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3794_valid endpointValue3795_valid endpointPass3794_4
private theorem n3794_0_0j10 : SpanFeatureComponent (atomOwner ⟨3794,by decide⟩) 126 (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) (⟨132440881,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3794_valid endpointValue3795_valid endpointPass3794_10
theorem atomReplay3794 : Numerics.SpanFeatureBounds (atomOwner ⟨3794,by decide⟩) (atomSpan ⟨3794,by decide⟩) (atomLeft ⟨3794,by decide⟩) (atomRight ⟨3794,by decide⟩) := by
  have hs : atomSpan ⟨3794,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3794,by decide⟩ = (⟨28606819447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3794,by decide⟩ = (⟨132440881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3794_0_0j0
  · exact n3794_0_0j1
  · exact n3794_0_0j2
  · exact n3794_0_0j3
  · exact n3794_0_0j4
  · exact n3794_0_0j5
  · exact n3794_0_0j6
  · exact n3794_0_0j7
  · exact n3794_0_0j8
  · exact n3794_0_0j9
  · exact n3794_0_0j10
private theorem n3795_0_0j0 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t0
private theorem n3795_0_0j1 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t1
private theorem n3795_0_0j2 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t2
private theorem n3795_0_0j3 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t3
private theorem n3795_0_0j5 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t5
private theorem n3795_0_0j6 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3795_0_0v (fun _ => activeSpan126) n3795_0_0t6
private theorem n3795_0_0j7 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t7
private theorem n3795_0_0j8 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t8
private theorem n3795_0_0j9 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3795_0_0v (by simp) n3795_0_0t9
private theorem n3795_0_0j4 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3795_valid endpointValue3796_valid endpointPass3795_4
private theorem n3795_0_0j10 : SpanFeatureComponent (atomOwner ⟨3795,by decide⟩) 126 (⟨132440881,209715200,by decide,by decide⟩ : ℚ) (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3795_valid endpointValue3796_valid endpointPass3795_10
theorem atomReplay3795 : Numerics.SpanFeatureBounds (atomOwner ⟨3795,by decide⟩) (atomSpan ⟨3795,by decide⟩) (atomLeft ⟨3795,by decide⟩) (atomRight ⟨3795,by decide⟩) := by
  have hs : atomSpan ⟨3795,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3795,by decide⟩ = (⟨132440881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3795,by decide⟩ = (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3795_0_0j0
  · exact n3795_0_0j1
  · exact n3795_0_0j2
  · exact n3795_0_0j3
  · exact n3795_0_0j4
  · exact n3795_0_0j5
  · exact n3795_0_0j6
  · exact n3795_0_0j7
  · exact n3795_0_0j8
  · exact n3795_0_0j9
  · exact n3795_0_0j10
private theorem n3796_0_0j0 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t0
private theorem n3796_0_0j1 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t1
private theorem n3796_0_0j2 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t2
private theorem n3796_0_0j3 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t3
private theorem n3796_0_0j5 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t5
private theorem n3796_0_0j6 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3796_0_0v (fun _ => activeSpan126) n3796_0_0t6
private theorem n3796_0_0j7 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t7
private theorem n3796_0_0j8 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t8
private theorem n3796_0_0j9 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3796_0_0v (by simp) n3796_0_0t9
private theorem n3796_0_0j4 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3796_valid endpointValue3797_valid endpointPass3796_4
private theorem n3796_0_0j10 : SpanFeatureComponent (atomOwner ⟨3796,by decide⟩) 126 (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) (⟨447000841,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3796_valid endpointValue3797_valid endpointPass3796_10
theorem atomReplay3796 : Numerics.SpanFeatureBounds (atomOwner ⟨3796,by decide⟩) (atomSpan ⟨3796,by decide⟩) (atomLeft ⟨3796,by decide⟩) (atomRight ⟨3796,by decide⟩) := by
  have hs : atomSpan ⟨3796,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3796,by decide⟩ = (⟨28607641757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3796,by decide⟩ = (⟨447000841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3796_0_0j0
  · exact n3796_0_0j1
  · exact n3796_0_0j2
  · exact n3796_0_0j3
  · exact n3796_0_0j4
  · exact n3796_0_0j5
  · exact n3796_0_0j6
  · exact n3796_0_0j7
  · exact n3796_0_0j8
  · exact n3796_0_0j9
  · exact n3796_0_0j10
private theorem n3797_0_0j0 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t0
private theorem n3797_0_0j1 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t1
private theorem n3797_0_0j2 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t2
private theorem n3797_0_0j3 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t3
private theorem n3797_0_0j5 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t5
private theorem n3797_0_0j6 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3797_0_0v (fun _ => activeSpan126) n3797_0_0t6
private theorem n3797_0_0j7 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t7
private theorem n3797_0_0j8 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t8
private theorem n3797_0_0j9 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3797_0_0v (by simp) n3797_0_0t9
private theorem n3797_0_0j4 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3797_valid endpointValue3798_valid endpointPass3797_4
private theorem n3797_0_0j10 : SpanFeatureComponent (atomOwner ⟨3797,by decide⟩) 126 (⟨447000841,707788800,by decide,by decide⟩ : ℚ) (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3797_valid endpointValue3798_valid endpointPass3797_10
theorem atomReplay3797 : Numerics.SpanFeatureBounds (atomOwner ⟨3797,by decide⟩) (atomSpan ⟨3797,by decide⟩) (atomLeft ⟨3797,by decide⟩) (atomRight ⟨3797,by decide⟩) := by
  have hs : atomSpan ⟨3797,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3797,by decide⟩ = (⟨447000841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3797,by decide⟩ = (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3797_0_0j0
  · exact n3797_0_0j1
  · exact n3797_0_0j2
  · exact n3797_0_0j3
  · exact n3797_0_0j4
  · exact n3797_0_0j5
  · exact n3797_0_0j6
  · exact n3797_0_0j7
  · exact n3797_0_0j8
  · exact n3797_0_0j9
  · exact n3797_0_0j10
private theorem n3798_0_0j0 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t0
private theorem n3798_0_0j1 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t1
private theorem n3798_0_0j2 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t2
private theorem n3798_0_0j3 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t3
private theorem n3798_0_0j5 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t5
private theorem n3798_0_0j6 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3798_0_0v (fun _ => activeSpan126) n3798_0_0t6
private theorem n3798_0_0j7 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t7
private theorem n3798_0_0j8 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t8
private theorem n3798_0_0j9 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3798_0_0v (by simp) n3798_0_0t9
private theorem n3798_0_0j4 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3798_valid endpointValue3799_valid endpointPass3798_4
private theorem n3798_0_0j10 : SpanFeatureComponent (atomOwner ⟨3798,by decide⟩) 126 (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3798_valid endpointValue3799_valid endpointPass3798_10
theorem atomReplay3798 : Numerics.SpanFeatureBounds (atomOwner ⟨3798,by decide⟩) (atomSpan ⟨3798,by decide⟩) (atomLeft ⟨3798,by decide⟩) (atomRight ⟨3798,by decide⟩) := by
  have hs : atomSpan ⟨3798,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3798,by decide⟩ = (⟨1059572833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3798,by decide⟩ = (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3798_0_0j0
  · exact n3798_0_0j1
  · exact n3798_0_0j2
  · exact n3798_0_0j3
  · exact n3798_0_0j4
  · exact n3798_0_0j5
  · exact n3798_0_0j6
  · exact n3798_0_0j7
  · exact n3798_0_0j8
  · exact n3798_0_0j9
  · exact n3798_0_0j10
private theorem n3799_0_0j0 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t0
private theorem n3799_0_0j1 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t1
private theorem n3799_0_0j2 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t2
private theorem n3799_0_0j3 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t3
private theorem n3799_0_0j5 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t5
private theorem n3799_0_0j6 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3799_0_0v (fun _ => activeSpan126) n3799_0_0t6
private theorem n3799_0_0j7 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t7
private theorem n3799_0_0j8 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t8
private theorem n3799_0_0j9 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3799_0_0v (by simp) n3799_0_0t9
private theorem n3799_0_0j4 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3799_valid endpointValue3800_valid endpointPass3799_4
private theorem n3799_0_0j10 : SpanFeatureComponent (atomOwner ⟨3799,by decide⟩) 126 (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3799_valid endpointValue3800_valid endpointPass3799_10
theorem atomReplay3799 : Numerics.SpanFeatureBounds (atomOwner ⟨3799,by decide⟩) (atomSpan ⟨3799,by decide⟩) (atomLeft ⟨3799,by decide⟩) (atomRight ⟨3799,by decide⟩) := by
  have hs : atomSpan ⟨3799,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3799,by decide⟩ = (⟨3576109969,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3799,by decide⟩ = (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3799_0_0j0
  · exact n3799_0_0j1
  · exact n3799_0_0j2
  · exact n3799_0_0j3
  · exact n3799_0_0j4
  · exact n3799_0_0j5
  · exact n3799_0_0j6
  · exact n3799_0_0j7
  · exact n3799_0_0j8
  · exact n3799_0_0j9
  · exact n3799_0_0j10
private theorem n3800_0_0j0 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t0
private theorem n3800_0_0j1 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t1
private theorem n3800_0_0j2 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t2
private theorem n3800_0_0j3 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t3
private theorem n3800_0_0j5 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t5
private theorem n3800_0_0j6 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3800_0_0v (fun _ => activeSpan126) n3800_0_0t6
private theorem n3800_0_0j7 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t7
private theorem n3800_0_0j8 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t8
private theorem n3800_0_0j9 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3800_0_0v (by simp) n3800_0_0t9
private theorem n3800_0_0j4 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3800_valid endpointValue3801_valid endpointPass3800_4
private theorem n3800_0_0j10 : SpanFeatureComponent (atomOwner ⟨3800,by decide⟩) 126 (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) (⟨32337,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3800_valid endpointValue3801_valid endpointPass3800_10
theorem atomReplay3800 : Numerics.SpanFeatureBounds (atomOwner ⟨3800,by decide⟩) (atomSpan ⟨3800,by decide⟩) (atomLeft ⟨3800,by decide⟩) (atomRight ⟨3800,by decide⟩) := by
  have hs : atomSpan ⟨3800,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3800,by decide⟩ = (⟨28609293601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3800,by decide⟩ = (⟨32337,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3800_0_0j0
  · exact n3800_0_0j1
  · exact n3800_0_0j2
  · exact n3800_0_0j3
  · exact n3800_0_0j4
  · exact n3800_0_0j5
  · exact n3800_0_0j6
  · exact n3800_0_0j7
  · exact n3800_0_0j8
  · exact n3800_0_0j9
  · exact n3800_0_0j10
private theorem n3801_0_0j0 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t0
private theorem n3801_0_0j1 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t1
private theorem n3801_0_0j2 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t2
private theorem n3801_0_0j3 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t3
private theorem n3801_0_0j5 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t5
private theorem n3801_0_0j6 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3801_0_0v (fun _ => activeSpan126) n3801_0_0t6
private theorem n3801_0_0j7 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t7
private theorem n3801_0_0j8 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t8
private theorem n3801_0_0j9 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3801_0_0v (by simp) n3801_0_0t9
private theorem n3801_0_0j4 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3801_valid endpointValue3802_valid endpointPass3801_4
private theorem n3801_0_0j10 : SpanFeatureComponent (atomOwner ⟨3801,by decide⟩) 126 (⟨32337,51200,by decide,by decide⟩ : ℚ) (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3801_valid endpointValue3802_valid endpointPass3801_10
theorem atomReplay3801 : Numerics.SpanFeatureBounds (atomOwner ⟨3801,by decide⟩) (atomSpan ⟨3801,by decide⟩) (atomLeft ⟨3801,by decide⟩) (atomRight ⟨3801,by decide⟩) := by
  have hs : atomSpan ⟨3801,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3801,by decide⟩ = (⟨32337,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3801,by decide⟩ = (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3801_0_0j0
  · exact n3801_0_0j1
  · exact n3801_0_0j2
  · exact n3801_0_0j3
  · exact n3801_0_0j4
  · exact n3801_0_0j5
  · exact n3801_0_0j6
  · exact n3801_0_0j7
  · exact n3801_0_0j8
  · exact n3801_0_0j9
  · exact n3801_0_0j10
private theorem n3802_0_0j0 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t0
private theorem n3802_0_0j1 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t1
private theorem n3802_0_0j2 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t2
private theorem n3802_0_0j3 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t3
private theorem n3802_0_0j5 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t5
private theorem n3802_0_0j6 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3802_0_0v (fun _ => activeSpan126) n3802_0_0t6
private theorem n3802_0_0j7 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t7
private theorem n3802_0_0j8 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t8
private theorem n3802_0_0j9 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3802_0_0v (by simp) n3802_0_0t9
private theorem n3802_0_0j4 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3802_valid endpointValue3803_valid endpointPass3802_4
private theorem n3802_0_0j10 : SpanFeatureComponent (atomOwner ⟨3802,by decide⟩) 126 (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3802_valid endpointValue3803_valid endpointPass3802_10
theorem atomReplay3802 : Numerics.SpanFeatureBounds (atomOwner ⟨3802,by decide⟩) (atomSpan ⟨3802,by decide⟩) (atomLeft ⟨3802,by decide⟩) (atomRight ⟨3802,by decide⟩) := by
  have hs : atomSpan ⟨3802,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3802,by decide⟩ = (⟨28610123039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3802,by decide⟩ = (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3802_0_0j0
  · exact n3802_0_0j1
  · exact n3802_0_0j2
  · exact n3802_0_0j3
  · exact n3802_0_0j4
  · exact n3802_0_0j5
  · exact n3802_0_0j6
  · exact n3802_0_0j7
  · exact n3802_0_0j8
  · exact n3802_0_0j9
  · exact n3802_0_0j10
private theorem n3803_0_0j0 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t0
private theorem n3803_0_0j1 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t1
private theorem n3803_0_0j2 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t2
private theorem n3803_0_0j3 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t3
private theorem n3803_0_0j5 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t5
private theorem n3803_0_0j6 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3803_0_0v (fun _ => activeSpan126) n3803_0_0t6
private theorem n3803_0_0j7 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t7
private theorem n3803_0_0j8 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t8
private theorem n3803_0_0j9 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3803_0_0v (by simp) n3803_0_0t9
private theorem n3803_0_0j4 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3803_valid endpointValue3804_valid endpointPass3803_4
private theorem n3803_0_0j10 : SpanFeatureComponent (atomOwner ⟨3803,by decide⟩) 126 (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3803_valid endpointValue3804_valid endpointPass3803_10
theorem atomReplay3803 : Numerics.SpanFeatureBounds (atomOwner ⟨3803,by decide⟩) (atomSpan ⟨3803,by decide⟩) (atomLeft ⟨3803,by decide⟩) (atomRight ⟨3803,by decide⟩) := by
  have hs : atomSpan ⟨3803,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3803,by decide⟩ = (⟨3576317327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3803,by decide⟩ = (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3803_0_0j0
  · exact n3803_0_0j1
  · exact n3803_0_0j2
  · exact n3803_0_0j3
  · exact n3803_0_0j4
  · exact n3803_0_0j5
  · exact n3803_0_0j6
  · exact n3803_0_0j7
  · exact n3803_0_0j8
  · exact n3803_0_0j9
  · exact n3803_0_0j10
private theorem n3804_0_0j0 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t0
private theorem n3804_0_0j1 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t1
private theorem n3804_0_0j2 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t2
private theorem n3804_0_0j3 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t3
private theorem n3804_0_0j5 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t5
private theorem n3804_0_0j6 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3804_0_0v (fun _ => activeSpan126) n3804_0_0t6
private theorem n3804_0_0j7 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t7
private theorem n3804_0_0j8 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t8
private theorem n3804_0_0j9 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3804_0_0v (by simp) n3804_0_0t9
private theorem n3804_0_0j4 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3804_valid endpointValue3805_valid endpointPass3804_4
private theorem n3804_0_0j10 : SpanFeatureComponent (atomOwner ⟨3804,by decide⟩) 126 (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) (⟨447052679,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3804_valid endpointValue3805_valid endpointPass3804_10
theorem atomReplay3804 : Numerics.SpanFeatureBounds (atomOwner ⟨3804,by decide⟩) (atomSpan ⟨3804,by decide⟩) (atomLeft ⟨3804,by decide⟩) (atomRight ⟨3804,by decide⟩) := by
  have hs : atomSpan ⟨3804,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3804,by decide⟩ = (⟨1059664991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3804,by decide⟩ = (⟨447052679,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3804_0_0j0
  · exact n3804_0_0j1
  · exact n3804_0_0j2
  · exact n3804_0_0j3
  · exact n3804_0_0j4
  · exact n3804_0_0j5
  · exact n3804_0_0j6
  · exact n3804_0_0j7
  · exact n3804_0_0j8
  · exact n3804_0_0j9
  · exact n3804_0_0j10
private theorem n3805_0_0j0 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t0
private theorem n3805_0_0j1 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t1
private theorem n3805_0_0j2 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t2
private theorem n3805_0_0j3 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t3
private theorem n3805_0_0j5 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t5
private theorem n3805_0_0j6 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3805_0_0v (fun _ => activeSpan126) n3805_0_0t6
private theorem n3805_0_0j7 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t7
private theorem n3805_0_0j8 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t8
private theorem n3805_0_0j9 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3805_0_0v (by simp) n3805_0_0t9
private theorem n3805_0_0j4 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3805_valid endpointValue3806_valid endpointPass3805_4
private theorem n3805_0_0j10 : SpanFeatureComponent (atomOwner ⟨3805,by decide⟩) 126 (⟨447052679,707788800,by decide,by decide⟩ : ℚ) (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3805_valid endpointValue3806_valid endpointPass3805_10
theorem atomReplay3805 : Numerics.SpanFeatureBounds (atomOwner ⟨3805,by decide⟩) (atomSpan ⟨3805,by decide⟩) (atomLeft ⟨3805,by decide⟩) (atomRight ⟨3805,by decide⟩) := by
  have hs : atomSpan ⟨3805,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3805,by decide⟩ = (⟨447052679,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3805,by decide⟩ = (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3805_0_0j0
  · exact n3805_0_0j1
  · exact n3805_0_0j2
  · exact n3805_0_0j3
  · exact n3805_0_0j4
  · exact n3805_0_0j5
  · exact n3805_0_0j6
  · exact n3805_0_0j7
  · exact n3805_0_0j8
  · exact n3805_0_0j9
  · exact n3805_0_0j10
private theorem n3806_0_0j0 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t0
private theorem n3806_0_0j1 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t1
private theorem n3806_0_0j2 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t2
private theorem n3806_0_0j3 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t3
private theorem n3806_0_0j5 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t5
private theorem n3806_0_0j6 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3806_0_0v (fun _ => activeSpan126) n3806_0_0t6
private theorem n3806_0_0j7 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t7
private theorem n3806_0_0j8 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t8
private theorem n3806_0_0j9 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3806_0_0v (by simp) n3806_0_0t9
private theorem n3806_0_0j4 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3806_valid endpointValue3807_valid endpointPass3806_4
private theorem n3806_0_0j10 : SpanFeatureComponent (atomOwner ⟨3806,by decide⟩) 126 (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) (⟨132463919,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3806_valid endpointValue3807_valid endpointPass3806_10
theorem atomReplay3806 : Numerics.SpanFeatureBounds (atomOwner ⟨3806,by decide⟩) (atomSpan ⟨3806,by decide⟩) (atomLeft ⟨3806,by decide⟩) (atomRight ⟨3806,by decide⟩) := by
  have hs : atomSpan ⟨3806,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3806,by decide⟩ = (⟨28611788707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3806,by decide⟩ = (⟨132463919,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3806_0_0j0
  · exact n3806_0_0j1
  · exact n3806_0_0j2
  · exact n3806_0_0j3
  · exact n3806_0_0j4
  · exact n3806_0_0j5
  · exact n3806_0_0j6
  · exact n3806_0_0j7
  · exact n3806_0_0j8
  · exact n3806_0_0j9
  · exact n3806_0_0j10
private theorem n3807_0_0j0 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t0
private theorem n3807_0_0j1 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t1
private theorem n3807_0_0j2 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t2
private theorem n3807_0_0j3 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t3
private theorem n3807_0_0j5 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t5
private theorem n3807_0_0j6 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3807_0_0v (fun _ => activeSpan126) n3807_0_0t6
private theorem n3807_0_0j7 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t7
private theorem n3807_0_0j8 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t8
private theorem n3807_0_0j9 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3807_0_0v (by simp) n3807_0_0t9
private theorem n3807_0_0j4 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3807_valid endpointValue3808_valid endpointPass3807_4
private theorem n3807_0_0j10 : SpanFeatureComponent (atomOwner ⟨3807,by decide⟩) 126 (⟨132463919,209715200,by decide,by decide⟩ : ℚ) (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3807_valid endpointValue3808_valid endpointPass3807_10
theorem atomReplay3807 : Numerics.SpanFeatureBounds (atomOwner ⟨3807,by decide⟩) (atomSpan ⟨3807,by decide⟩) (atomLeft ⟨3807,by decide⟩) (atomRight ⟨3807,by decide⟩) := by
  have hs : atomSpan ⟨3807,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3807,by decide⟩ = (⟨132463919,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3807,by decide⟩ = (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3807_0_0j0
  · exact n3807_0_0j1
  · exact n3807_0_0j2
  · exact n3807_0_0j3
  · exact n3807_0_0j4
  · exact n3807_0_0j5
  · exact n3807_0_0j6
  · exact n3807_0_0j7
  · exact n3807_0_0j8
  · exact n3807_0_0j9
  · exact n3807_0_0j10

theorem replayPart118 : CoversIndices AtomReplayed 3776 3808 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3776 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3776
  · intro h
    exact atomReplay3777
  · intro h
    exact atomReplay3778
  · intro h
    exact atomReplay3779
  · intro h
    exact atomReplay3780
  · intro h
    exact atomReplay3781
  · intro h
    exact atomReplay3782
  · intro h
    exact atomReplay3783
  · intro h
    exact atomReplay3784
  · intro h
    exact atomReplay3785
  · intro h
    exact atomReplay3786
  · intro h
    exact atomReplay3787
  · intro h
    exact atomReplay3788
  · intro h
    exact atomReplay3789
  · intro h
    exact atomReplay3790
  · intro h
    exact atomReplay3791
  · intro h
    exact atomReplay3792
  · intro h
    exact atomReplay3793
  · intro h
    exact atomReplay3794
  · intro h
    exact atomReplay3795
  · intro h
    exact atomReplay3796
  · intro h
    exact atomReplay3797
  · intro h
    exact atomReplay3798
  · intro h
    exact atomReplay3799
  · intro h
    exact atomReplay3800
  · intro h
    exact atomReplay3801
  · intro h
    exact atomReplay3802
  · intro h
    exact atomReplay3803
  · intro h
    exact atomReplay3804
  · intro h
    exact atomReplay3805
  · intro h
    exact atomReplay3806
  · intro h
    exact atomReplay3807
end Frankl.CertificateFeature
