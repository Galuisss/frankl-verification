import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part055
import Frankl.CertificateFeatureReplay.Part053
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1760_0_0j0 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t0
private theorem n1760_0_0j1 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t1
private theorem n1760_0_0j2 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t2
private theorem n1760_0_0j3 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t3
private theorem n1760_0_0j5 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t5
private theorem n1760_0_0j6 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1760_0_0v (fun _ => activeSpan122) n1760_0_0t6
private theorem n1760_0_0j7 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t7
private theorem n1760_0_0j8 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t8
private theorem n1760_0_0j9 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1760_0_0v (by simp) n1760_0_0t9
private theorem n1760_0_0j4 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1760_valid endpointValue1761_valid endpointPass1760_4
private theorem n1760_0_0j10 : SpanFeatureComponent (atomOwner ⟨1760,by decide⟩) 122 (⟨128870473,209715200,by decide,by decide⟩ : ℚ) (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1760_valid endpointValue1761_valid endpointPass1760_10
theorem atomReplay1760 : Numerics.SpanFeatureBounds (atomOwner ⟨1760,by decide⟩) (atomSpan ⟨1760,by decide⟩) (atomLeft ⟨1760,by decide⟩) (atomRight ⟨1760,by decide⟩) := by
  have hs : atomSpan ⟨1760,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1760,by decide⟩ = (⟨128870473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1760,by decide⟩ = (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1760_0_0j0
  · exact n1760_0_0j1
  · exact n1760_0_0j2
  · exact n1760_0_0j3
  · exact n1760_0_0j4
  · exact n1760_0_0j5
  · exact n1760_0_0j6
  · exact n1760_0_0j7
  · exact n1760_0_0j8
  · exact n1760_0_0j9
  · exact n1760_0_0j10
private theorem n1761_0_0j0 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t0
private theorem n1761_0_0j1 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t1
private theorem n1761_0_0j2 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t2
private theorem n1761_0_0j3 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t3
private theorem n1761_0_0j5 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t5
private theorem n1761_0_0j6 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1761_0_0v (fun _ => activeSpan122) n1761_0_0t6
private theorem n1761_0_0j7 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t7
private theorem n1761_0_0j8 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t8
private theorem n1761_0_0j9 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1761_0_0v (by simp) n1761_0_0t9
private theorem n1761_0_0j4 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1761_valid endpointValue1762_valid endpointPass1761_4
private theorem n1761_0_0j10 : SpanFeatureComponent (atomOwner ⟨1761,by decide⟩) 122 (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) (⟨434946493,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1761_valid endpointValue1762_valid endpointPass1761_10
theorem atomReplay1761 : Numerics.SpanFeatureBounds (atomOwner ⟨1761,by decide⟩) (atomSpan ⟨1761,by decide⟩) (atomLeft ⟨1761,by decide⟩) (atomRight ⟨1761,by decide⟩) := by
  have hs : atomSpan ⟨1761,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1761,by decide⟩ = (⟨5567259913,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1761,by decide⟩ = (⟨434946493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1761_0_0j0
  · exact n1761_0_0j1
  · exact n1761_0_0j2
  · exact n1761_0_0j3
  · exact n1761_0_0j4
  · exact n1761_0_0j5
  · exact n1761_0_0j6
  · exact n1761_0_0j7
  · exact n1761_0_0j8
  · exact n1761_0_0j9
  · exact n1761_0_0j10
private theorem n1762_0_0j0 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t0
private theorem n1762_0_0j1 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t1
private theorem n1762_0_0j2 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t2
private theorem n1762_0_0j3 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t3
private theorem n1762_0_0j5 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t5
private theorem n1762_0_0j6 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1762_0_0v (fun _ => activeSpan122) n1762_0_0t6
private theorem n1762_0_0j7 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t7
private theorem n1762_0_0j8 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t8
private theorem n1762_0_0j9 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1762_0_0v (by simp) n1762_0_0t9
private theorem n1762_0_0j4 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1762_valid endpointValue1763_valid endpointPass1762_4
private theorem n1762_0_0j10 : SpanFeatureComponent (atomOwner ⟨1762,by decide⟩) 122 (⟨434946493,707788800,by decide,by decide⟩ : ℚ) (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1762_valid endpointValue1763_valid endpointPass1762_10
theorem atomReplay1762 : Numerics.SpanFeatureBounds (atomOwner ⟨1762,by decide⟩) (atomSpan ⟨1762,by decide⟩) (atomLeft ⟨1762,by decide⟩) (atomRight ⟨1762,by decide⟩) := by
  have hs : atomSpan ⟨1762,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1762,by decide⟩ = (⟨434946493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1762,by decide⟩ = (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1762_0_0j0
  · exact n1762_0_0j1
  · exact n1762_0_0j2
  · exact n1762_0_0j3
  · exact n1762_0_0j4
  · exact n1762_0_0j5
  · exact n1762_0_0j6
  · exact n1762_0_0j7
  · exact n1762_0_0j8
  · exact n1762_0_0j9
  · exact n1762_0_0j10
private theorem n1763_0_0j0 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t0
private theorem n1763_0_0j1 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t1
private theorem n1763_0_0j2 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t2
private theorem n1763_0_0j3 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t3
private theorem n1763_0_0j5 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t5
private theorem n1763_0_0j6 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1763_0_0v (fun _ => activeSpan122) n1763_0_0t6
private theorem n1763_0_0j7 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t7
private theorem n1763_0_0j8 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t8
private theorem n1763_0_0j9 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1763_0_0v (by simp) n1763_0_0t9
private theorem n1763_0_0j4 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1763_valid endpointValue1764_valid endpointPass1763_4
private theorem n1763_0_0j10 : SpanFeatureComponent (atomOwner ⟨1763,by decide⟩) 122 (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1763_valid endpointValue1764_valid endpointPass1763_10
theorem atomReplay1763 : Numerics.SpanFeatureBounds (atomOwner ⟨1763,by decide⟩) (atomSpan ⟨1763,by decide⟩) (atomLeft ⟨1763,by decide⟩) (atomRight ⟨1763,by decide⟩) := by
  have hs : atomSpan ⟨1763,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1763,by decide⟩ = (⟨1030994449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1763,by decide⟩ = (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1763_0_0j0
  · exact n1763_0_0j1
  · exact n1763_0_0j2
  · exact n1763_0_0j3
  · exact n1763_0_0j4
  · exact n1763_0_0j5
  · exact n1763_0_0j6
  · exact n1763_0_0j7
  · exact n1763_0_0j8
  · exact n1763_0_0j9
  · exact n1763_0_0j10
private theorem n1764_0_0j0 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t0
private theorem n1764_0_0j1 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t1
private theorem n1764_0_0j2 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t2
private theorem n1764_0_0j3 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t3
private theorem n1764_0_0j5 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t5
private theorem n1764_0_0j6 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1764_0_0v (fun _ => activeSpan122) n1764_0_0t6
private theorem n1764_0_0j7 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t7
private theorem n1764_0_0j8 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t8
private theorem n1764_0_0j9 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1764_0_0v (by simp) n1764_0_0t9
private theorem n1764_0_0j4 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1764_valid endpointValue1765_valid endpointPass1764_4
private theorem n1764_0_0j10 : SpanFeatureComponent (atomOwner ⟨1764,by decide⟩) 122 (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1764_valid endpointValue1765_valid endpointPass1764_10
theorem atomReplay1764 : Numerics.SpanFeatureBounds (atomOwner ⟨1764,by decide⟩) (atomSpan ⟨1764,by decide⟩) (atomLeft ⟨1764,by decide⟩) (atomRight ⟨1764,by decide⟩) := by
  have hs : atomSpan ⟨1764,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1764,by decide⟩ = (⟨3479640409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1764,by decide⟩ = (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1764_0_0j0
  · exact n1764_0_0j1
  · exact n1764_0_0j2
  · exact n1764_0_0j3
  · exact n1764_0_0j4
  · exact n1764_0_0j5
  · exact n1764_0_0j6
  · exact n1764_0_0j7
  · exact n1764_0_0j8
  · exact n1764_0_0j9
  · exact n1764_0_0j10
private theorem n1765_0_0j0 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t0
private theorem n1765_0_0j1 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t1
private theorem n1765_0_0j2 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t2
private theorem n1765_0_0j3 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t3
private theorem n1765_0_0j5 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t5
private theorem n1765_0_0j6 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1765_0_0v (fun _ => activeSpan122) n1765_0_0t6
private theorem n1765_0_0j7 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t7
private theorem n1765_0_0j8 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t8
private theorem n1765_0_0j9 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1765_0_0v (by simp) n1765_0_0t9
private theorem n1765_0_0j4 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1765_valid endpointValue1766_valid endpointPass1765_4
private theorem n1765_0_0j10 : SpanFeatureComponent (atomOwner ⟨1765,by decide⟩) 122 (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) (⟨50343,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1765_valid endpointValue1766_valid endpointPass1765_10
theorem atomReplay1765 : Numerics.SpanFeatureBounds (atomOwner ⟨1765,by decide⟩) (atomSpan ⟨1765,by decide⟩) (atomLeft ⟨1765,by decide⟩) (atomRight ⟨1765,by decide⟩) := by
  have hs : atomSpan ⟨1765,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1765,by decide⟩ = (⟨27837394993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1765,by decide⟩ = (⟨50343,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1765_0_0j0
  · exact n1765_0_0j1
  · exact n1765_0_0j2
  · exact n1765_0_0j3
  · exact n1765_0_0j4
  · exact n1765_0_0j5
  · exact n1765_0_0j6
  · exact n1765_0_0j7
  · exact n1765_0_0j8
  · exact n1765_0_0j9
  · exact n1765_0_0j10
private theorem n1766_0_0j0 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t0
private theorem n1766_0_0j1 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t1
private theorem n1766_0_0j2 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t2
private theorem n1766_0_0j3 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t3
private theorem n1766_0_0j5 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t5
private theorem n1766_0_0j6 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1766_0_0v (fun _ => activeSpan122) n1766_0_0t6
private theorem n1766_0_0j7 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t7
private theorem n1766_0_0j8 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t8
private theorem n1766_0_0j9 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1766_0_0v (by simp) n1766_0_0t9
private theorem n1766_0_0j4 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1766_valid endpointValue1767_valid endpointPass1766_4
private theorem n1766_0_0j10 : SpanFeatureComponent (atomOwner ⟨1766,by decide⟩) 122 (⟨50343,81920,by decide,by decide⟩ : ℚ) (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1766_valid endpointValue1767_valid endpointPass1766_10
theorem atomReplay1766 : Numerics.SpanFeatureBounds (atomOwner ⟨1766,by decide⟩) (atomSpan ⟨1766,by decide⟩) (atomLeft ⟨1766,by decide⟩) (atomRight ⟨1766,by decide⟩) := by
  have hs : atomSpan ⟨1766,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1766,by decide⟩ = (⟨50343,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1766,by decide⟩ = (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1766_0_0j0
  · exact n1766_0_0j1
  · exact n1766_0_0j2
  · exact n1766_0_0j3
  · exact n1766_0_0j4
  · exact n1766_0_0j5
  · exact n1766_0_0j6
  · exact n1766_0_0j7
  · exact n1766_0_0j8
  · exact n1766_0_0j9
  · exact n1766_0_0j10
private theorem n1767_0_0j0 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t0
private theorem n1767_0_0j1 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t1
private theorem n1767_0_0j2 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t2
private theorem n1767_0_0j3 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t3
private theorem n1767_0_0j5 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t5
private theorem n1767_0_0j6 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1767_0_0v (fun _ => activeSpan122) n1767_0_0t6
private theorem n1767_0_0j7 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t7
private theorem n1767_0_0j8 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t8
private theorem n1767_0_0j9 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1767_0_0v (by simp) n1767_0_0t9
private theorem n1767_0_0j4 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1767_valid endpointValue1768_valid endpointPass1767_4
private theorem n1767_0_0j10 : SpanFeatureComponent (atomOwner ⟨1767,by decide⟩) 122 (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1767_valid endpointValue1768_valid endpointPass1767_10
theorem atomReplay1767 : Numerics.SpanFeatureBounds (atomOwner ⟨1767,by decide⟩) (atomSpan ⟨1767,by decide⟩) (atomLeft ⟨1767,by decide⟩) (atomRight ⟨1767,by decide⟩) := by
  have hs : atomSpan ⟨1767,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1767,by decide⟩ = (⟨27837934127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1767,by decide⟩ = (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1767_0_0j0
  · exact n1767_0_0j1
  · exact n1767_0_0j2
  · exact n1767_0_0j3
  · exact n1767_0_0j4
  · exact n1767_0_0j5
  · exact n1767_0_0j6
  · exact n1767_0_0j7
  · exact n1767_0_0j8
  · exact n1767_0_0j9
  · exact n1767_0_0j10
private theorem n1768_0_0j0 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t0
private theorem n1768_0_0j1 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t1
private theorem n1768_0_0j2 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t2
private theorem n1768_0_0j3 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t3
private theorem n1768_0_0j5 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t5
private theorem n1768_0_0j6 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1768_0_0v (fun _ => activeSpan122) n1768_0_0t6
private theorem n1768_0_0j7 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t7
private theorem n1768_0_0j8 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t8
private theorem n1768_0_0j9 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1768_0_0v (by simp) n1768_0_0t9
private theorem n1768_0_0j4 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1768_valid endpointValue1769_valid endpointPass1768_4
private theorem n1768_0_0j10 : SpanFeatureComponent (atomOwner ⟨1768,by decide⟩) 122 (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1768_valid endpointValue1769_valid endpointPass1768_10
theorem atomReplay1768 : Numerics.SpanFeatureBounds (atomOwner ⟨1768,by decide⟩) (atomSpan ⟨1768,by decide⟩) (atomLeft ⟨1768,by decide⟩) (atomRight ⟨1768,by decide⟩) := by
  have hs : atomSpan ⟨1768,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1768,by decide⟩ = (⟨3479775191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1768,by decide⟩ = (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1768_0_0j0
  · exact n1768_0_0j1
  · exact n1768_0_0j2
  · exact n1768_0_0j3
  · exact n1768_0_0j4
  · exact n1768_0_0j5
  · exact n1768_0_0j6
  · exact n1768_0_0j7
  · exact n1768_0_0j8
  · exact n1768_0_0j9
  · exact n1768_0_0j10
private theorem n1769_0_0j0 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t0
private theorem n1769_0_0j1 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t1
private theorem n1769_0_0j2 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t2
private theorem n1769_0_0j3 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t3
private theorem n1769_0_0j5 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t5
private theorem n1769_0_0j6 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1769_0_0v (fun _ => activeSpan122) n1769_0_0t6
private theorem n1769_0_0j7 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t7
private theorem n1769_0_0j8 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t8
private theorem n1769_0_0j9 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1769_0_0v (by simp) n1769_0_0t9
private theorem n1769_0_0j4 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1769_valid endpointValue1770_valid endpointPass1769_4
private theorem n1769_0_0j10 : SpanFeatureComponent (atomOwner ⟨1769,by decide⟩) 122 (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) (⟨434980187,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1769_valid endpointValue1770_valid endpointPass1769_10
theorem atomReplay1769 : Numerics.SpanFeatureBounds (atomOwner ⟨1769,by decide⟩) (atomSpan ⟨1769,by decide⟩) (atomLeft ⟨1769,by decide⟩) (atomRight ⟨1769,by decide⟩) := by
  have hs : atomSpan ⟨1769,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1769,by decide⟩ = (⟨1031054351,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1769,by decide⟩ = (⟨434980187,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1769_0_0j0
  · exact n1769_0_0j1
  · exact n1769_0_0j2
  · exact n1769_0_0j3
  · exact n1769_0_0j4
  · exact n1769_0_0j5
  · exact n1769_0_0j6
  · exact n1769_0_0j7
  · exact n1769_0_0j8
  · exact n1769_0_0j9
  · exact n1769_0_0j10
private theorem n1770_0_0j0 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t0
private theorem n1770_0_0j1 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t1
private theorem n1770_0_0j2 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t2
private theorem n1770_0_0j3 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t3
private theorem n1770_0_0j5 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t5
private theorem n1770_0_0j6 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1770_0_0v (fun _ => activeSpan122) n1770_0_0t6
private theorem n1770_0_0j7 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t7
private theorem n1770_0_0j8 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t8
private theorem n1770_0_0j9 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1770_0_0v (by simp) n1770_0_0t9
private theorem n1770_0_0j4 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1770_valid endpointValue1771_valid endpointPass1770_4
private theorem n1770_0_0j10 : SpanFeatureComponent (atomOwner ⟨1770,by decide⟩) 122 (⟨434980187,707788800,by decide,by decide⟩ : ℚ) (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1770_valid endpointValue1771_valid endpointPass1770_10
theorem atomReplay1770 : Numerics.SpanFeatureBounds (atomOwner ⟨1770,by decide⟩) (atomSpan ⟨1770,by decide⟩) (atomLeft ⟨1770,by decide⟩) (atomRight ⟨1770,by decide⟩) := by
  have hs : atomSpan ⟨1770,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1770,by decide⟩ = (⟨434980187,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1770,by decide⟩ = (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1770_0_0j0
  · exact n1770_0_0j1
  · exact n1770_0_0j2
  · exact n1770_0_0j3
  · exact n1770_0_0j4
  · exact n1770_0_0j5
  · exact n1770_0_0j6
  · exact n1770_0_0j7
  · exact n1770_0_0j8
  · exact n1770_0_0j9
  · exact n1770_0_0j10
private theorem n1771_0_0j0 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t0
private theorem n1771_0_0j1 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t1
private theorem n1771_0_0j2 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t2
private theorem n1771_0_0j3 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t3
private theorem n1771_0_0j5 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t5
private theorem n1771_0_0j6 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1771_0_0v (fun _ => activeSpan122) n1771_0_0t6
private theorem n1771_0_0j7 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t7
private theorem n1771_0_0j8 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t8
private theorem n1771_0_0j9 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1771_0_0v (by simp) n1771_0_0t9
private theorem n1771_0_0j4 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1771_valid endpointValue1772_valid endpointPass1771_4
private theorem n1771_0_0j10 : SpanFeatureComponent (atomOwner ⟨1771,by decide⟩) 122 (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) (⟨128885447,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1771_valid endpointValue1772_valid endpointPass1771_10
theorem atomReplay1771 : Numerics.SpanFeatureBounds (atomOwner ⟨1771,by decide⟩) (atomSpan ⟨1771,by decide⟩) (atomLeft ⟨1771,by decide⟩) (atomRight ⟨1771,by decide⟩) := by
  have hs : atomSpan ⟨1771,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1771,by decide⟩ = (⟨5567798999,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1771,by decide⟩ = (⟨128885447,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1771_0_0j0
  · exact n1771_0_0j1
  · exact n1771_0_0j2
  · exact n1771_0_0j3
  · exact n1771_0_0j4
  · exact n1771_0_0j5
  · exact n1771_0_0j6
  · exact n1771_0_0j7
  · exact n1771_0_0j8
  · exact n1771_0_0j9
  · exact n1771_0_0j10
private theorem n1772_0_0j0 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t0
private theorem n1772_0_0j1 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t1
private theorem n1772_0_0j2 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t2
private theorem n1772_0_0j3 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t3
private theorem n1772_0_0j5 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t5
private theorem n1772_0_0j6 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1772_0_0v (fun _ => activeSpan122) n1772_0_0t6
private theorem n1772_0_0j7 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t7
private theorem n1772_0_0j8 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t8
private theorem n1772_0_0j9 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1772_0_0v (by simp) n1772_0_0t9
private theorem n1772_0_0j4 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1772_valid endpointValue1773_valid endpointPass1772_4
private theorem n1772_0_0j10 : SpanFeatureComponent (atomOwner ⟨1772,by decide⟩) 122 (⟨128885447,209715200,by decide,by decide⟩ : ℚ) (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1772_valid endpointValue1773_valid endpointPass1772_10
theorem atomReplay1772 : Numerics.SpanFeatureBounds (atomOwner ⟨1772,by decide⟩) (atomSpan ⟨1772,by decide⟩) (atomLeft ⟨1772,by decide⟩) (atomRight ⟨1772,by decide⟩) := by
  have hs : atomSpan ⟨1772,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1772,by decide⟩ = (⟨128885447,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1772,by decide⟩ = (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1772_0_0j0
  · exact n1772_0_0j1
  · exact n1772_0_0j2
  · exact n1772_0_0j3
  · exact n1772_0_0j4
  · exact n1772_0_0j5
  · exact n1772_0_0j6
  · exact n1772_0_0j7
  · exact n1772_0_0j8
  · exact n1772_0_0j9
  · exact n1772_0_0j10
private theorem n1773_0_0j0 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t0
private theorem n1773_0_0j1 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t1
private theorem n1773_0_0j2 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t2
private theorem n1773_0_0j3 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t3
private theorem n1773_0_0j5 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t5
private theorem n1773_0_0j6 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1773_0_0v (fun _ => activeSpan122) n1773_0_0t6
private theorem n1773_0_0j7 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t7
private theorem n1773_0_0j8 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t8
private theorem n1773_0_0j9 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1773_0_0v (by simp) n1773_0_0t9
private theorem n1773_0_0j4 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1773_valid endpointValue1774_valid endpointPass1773_4
private theorem n1773_0_0j10 : SpanFeatureComponent (atomOwner ⟨1773,by decide⟩) 122 (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) (⟨54374561,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1773_valid endpointValue1774_valid endpointPass1773_10
theorem atomReplay1773 : Numerics.SpanFeatureBounds (atomOwner ⟨1773,by decide⟩) (atomSpan ⟨1773,by decide⟩) (atomLeft ⟨1773,by decide⟩) (atomRight ⟨1773,by decide⟩) := by
  have hs : atomSpan ⟨1773,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1773,by decide⟩ = (⟨27839516633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1773,by decide⟩ = (⟨54374561,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1773_0_0j0
  · exact n1773_0_0j1
  · exact n1773_0_0j2
  · exact n1773_0_0j3
  · exact n1773_0_0j4
  · exact n1773_0_0j5
  · exact n1773_0_0j6
  · exact n1773_0_0j7
  · exact n1773_0_0j8
  · exact n1773_0_0j9
  · exact n1773_0_0j10
private theorem n1774_0_0j0 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t0
private theorem n1774_0_0j1 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t1
private theorem n1774_0_0j2 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t2
private theorem n1774_0_0j3 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t3
private theorem n1774_0_0j5 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t5
private theorem n1774_0_0j6 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1774_0_0v (fun _ => activeSpan122) n1774_0_0t6
private theorem n1774_0_0j7 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t7
private theorem n1774_0_0j8 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t8
private theorem n1774_0_0j9 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1774_0_0v (by simp) n1774_0_0t9
private theorem n1774_0_0j4 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1774_valid endpointValue1775_valid endpointPass1774_4
private theorem n1774_0_0j10 : SpanFeatureComponent (atomOwner ⟨1774,by decide⟩) 122 (⟨54374561,88473600,by decide,by decide⟩ : ℚ) (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1774_valid endpointValue1775_valid endpointPass1774_10
theorem atomReplay1774 : Numerics.SpanFeatureBounds (atomOwner ⟨1774,by decide⟩) (atomSpan ⟨1774,by decide⟩) (atomLeft ⟨1774,by decide⟩) (atomRight ⟨1774,by decide⟩) := by
  have hs : atomSpan ⟨1774,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1774,by decide⟩ = (⟨54374561,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1774,by decide⟩ = (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1774_0_0j0
  · exact n1774_0_0j1
  · exact n1774_0_0j2
  · exact n1774_0_0j3
  · exact n1774_0_0j4
  · exact n1774_0_0j5
  · exact n1774_0_0j6
  · exact n1774_0_0j7
  · exact n1774_0_0j8
  · exact n1774_0_0j9
  · exact n1774_0_0j10
private theorem n1775_0_0j0 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t0
private theorem n1775_0_0j1 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t1
private theorem n1775_0_0j2 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t2
private theorem n1775_0_0j3 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t3
private theorem n1775_0_0j5 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t5
private theorem n1775_0_0j6 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1775_0_0v (fun _ => activeSpan122) n1775_0_0t6
private theorem n1775_0_0j7 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t7
private theorem n1775_0_0j8 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t8
private theorem n1775_0_0j9 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1775_0_0v (by simp) n1775_0_0t9
private theorem n1775_0_0j4 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1775_valid endpointValue1776_valid endpointPass1775_4
private theorem n1775_0_0j10 : SpanFeatureComponent (atomOwner ⟨1775,by decide⟩) 122 (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1775_valid endpointValue1776_valid endpointPass1775_10
theorem atomReplay1775 : Numerics.SpanFeatureBounds (atomOwner ⟨1775,by decide⟩) (atomSpan ⟨1775,by decide⟩) (atomLeft ⟨1775,by decide⟩) (atomRight ⟨1775,by decide⟩) := by
  have hs : atomSpan ⟨1775,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1775,by decide⟩ = (⟨1031112309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1775,by decide⟩ = (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1775_0_0j0
  · exact n1775_0_0j1
  · exact n1775_0_0j2
  · exact n1775_0_0j3
  · exact n1775_0_0j4
  · exact n1775_0_0j5
  · exact n1775_0_0j6
  · exact n1775_0_0j7
  · exact n1775_0_0j8
  · exact n1775_0_0j9
  · exact n1775_0_0j10
private theorem n1776_0_0j0 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t0
private theorem n1776_0_0j1 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t1
private theorem n1776_0_0j2 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t2
private theorem n1776_0_0j3 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t3
private theorem n1776_0_0j5 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t5
private theorem n1776_0_0j6 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1776_0_0v (fun _ => activeSpan122) n1776_0_0t6
private theorem n1776_0_0j7 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t7
private theorem n1776_0_0j8 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t8
private theorem n1776_0_0j9 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1776_0_0v (by simp) n1776_0_0t9
private theorem n1776_0_0j4 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1776_valid endpointValue1777_valid endpointPass1776_4
private theorem n1776_0_0j10 : SpanFeatureComponent (atomOwner ⟨1776,by decide⟩) 122 (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1776_valid endpointValue1777_valid endpointPass1776_10
theorem atomReplay1776 : Numerics.SpanFeatureBounds (atomOwner ⟨1776,by decide⟩) (atomSpan ⟨1776,by decide⟩) (atomLeft ⟨1776,by decide⟩) (atomRight ⟨1776,by decide⟩) := by
  have hs : atomSpan ⟨1776,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1776,by decide⟩ = (⟨696007199,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1776,by decide⟩ = (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1776_0_0j0
  · exact n1776_0_0j1
  · exact n1776_0_0j2
  · exact n1776_0_0j3
  · exact n1776_0_0j4
  · exact n1776_0_0j5
  · exact n1776_0_0j6
  · exact n1776_0_0j7
  · exact n1776_0_0j8
  · exact n1776_0_0j9
  · exact n1776_0_0j10
private theorem n1777_0_0j0 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t0
private theorem n1777_0_0j1 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t1
private theorem n1777_0_0j2 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t2
private theorem n1777_0_0j3 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t3
private theorem n1777_0_0j5 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t5
private theorem n1777_0_0j6 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1777_0_0v (fun _ => activeSpan122) n1777_0_0t6
private theorem n1777_0_0j7 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t7
private theorem n1777_0_0j8 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t8
private theorem n1777_0_0j9 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1777_0_0v (by simp) n1777_0_0t9
private theorem n1777_0_0j4 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1777_valid endpointValue1778_valid endpointPass1777_4
private theorem n1777_0_0j10 : SpanFeatureComponent (atomOwner ⟨1777,by decide⟩) 122 (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) (⟨16111571,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1777_valid endpointValue1778_valid endpointPass1777_10
theorem atomReplay1777 : Numerics.SpanFeatureBounds (atomOwner ⟨1777,by decide⟩) (atomSpan ⟨1777,by decide⟩) (atomLeft ⟨1777,by decide⟩) (atomRight ⟨1777,by decide⟩) := by
  have hs : atomSpan ⟨1777,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1777,by decide⟩ = (⟨27840542077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1777,by decide⟩ = (⟨16111571,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1777_0_0j0
  · exact n1777_0_0j1
  · exact n1777_0_0j2
  · exact n1777_0_0j3
  · exact n1777_0_0j4
  · exact n1777_0_0j5
  · exact n1777_0_0j6
  · exact n1777_0_0j7
  · exact n1777_0_0j8
  · exact n1777_0_0j9
  · exact n1777_0_0j10
private theorem n1778_0_0j0 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t0
private theorem n1778_0_0j1 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t1
private theorem n1778_0_0j2 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t2
private theorem n1778_0_0j3 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t3
private theorem n1778_0_0j5 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t5
private theorem n1778_0_0j6 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1778_0_0v (fun _ => activeSpan122) n1778_0_0t6
private theorem n1778_0_0j7 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t7
private theorem n1778_0_0j8 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t8
private theorem n1778_0_0j9 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1778_0_0v (by simp) n1778_0_0t9
private theorem n1778_0_0j4 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1778_valid endpointValue1779_valid endpointPass1778_4
private theorem n1778_0_0j10 : SpanFeatureComponent (atomOwner ⟨1778,by decide⟩) 122 (⟨16111571,26214400,by decide,by decide⟩ : ℚ) (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1778_valid endpointValue1779_valid endpointPass1778_10
theorem atomReplay1778 : Numerics.SpanFeatureBounds (atomOwner ⟨1778,by decide⟩) (atomSpan ⟨1778,by decide⟩) (atomLeft ⟨1778,by decide⟩) (atomRight ⟨1778,by decide⟩) := by
  have hs : atomSpan ⟨1778,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1778,by decide⟩ = (⟨16111571,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1778,by decide⟩ = (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1778_0_0j0
  · exact n1778_0_0j1
  · exact n1778_0_0j2
  · exact n1778_0_0j3
  · exact n1778_0_0j4
  · exact n1778_0_0j5
  · exact n1778_0_0j6
  · exact n1778_0_0j7
  · exact n1778_0_0j8
  · exact n1778_0_0j9
  · exact n1778_0_0j10
private theorem n1779_0_0j0 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t0
private theorem n1779_0_0j1 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t1
private theorem n1779_0_0j2 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t2
private theorem n1779_0_0j3 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t3
private theorem n1779_0_0j5 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t5
private theorem n1779_0_0j6 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1779_0_0v (fun _ => activeSpan122) n1779_0_0t6
private theorem n1779_0_0j7 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t7
private theorem n1779_0_0j8 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t8
private theorem n1779_0_0j9 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1779_0_0v (by simp) n1779_0_0t9
private theorem n1779_0_0j4 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1779_valid endpointValue1780_valid endpointPass1779_4
private theorem n1779_0_0j10 : SpanFeatureComponent (atomOwner ⟨1779,by decide⟩) 122 (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1779_valid endpointValue1780_valid endpointPass1779_10
theorem atomReplay1779 : Numerics.SpanFeatureBounds (atomOwner ⟨1779,by decide⟩) (atomSpan ⟨1779,by decide⟩) (atomLeft ⟨1779,by decide⟩) (atomRight ⟨1779,by decide⟩) := by
  have hs : atomSpan ⟨1779,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1779,by decide⟩ = (⟨27841045787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1779,by decide⟩ = (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1779_0_0j0
  · exact n1779_0_0j1
  · exact n1779_0_0j2
  · exact n1779_0_0j3
  · exact n1779_0_0j4
  · exact n1779_0_0j5
  · exact n1779_0_0j6
  · exact n1779_0_0j7
  · exact n1779_0_0j8
  · exact n1779_0_0j9
  · exact n1779_0_0j10
private theorem n1780_0_0j0 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t0
private theorem n1780_0_0j1 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t1
private theorem n1780_0_0j2 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t2
private theorem n1780_0_0j3 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t3
private theorem n1780_0_0j5 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t5
private theorem n1780_0_0j6 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1780_0_0v (fun _ => activeSpan122) n1780_0_0t6
private theorem n1780_0_0j7 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t7
private theorem n1780_0_0j8 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t8
private theorem n1780_0_0j9 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1780_0_0v (by simp) n1780_0_0t9
private theorem n1780_0_0j4 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1780_valid endpointValue1781_valid endpointPass1780_4
private theorem n1780_0_0j10 : SpanFeatureComponent (atomOwner ⟨1780,by decide⟩) 122 (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) (⟨41246731,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1780_valid endpointValue1781_valid endpointPass1780_10
theorem atomReplay1780 : Numerics.SpanFeatureBounds (atomOwner ⟨1780,by decide⟩) (atomSpan ⟨1780,by decide⟩) (atomLeft ⟨1780,by decide⟩) (atomRight ⟨1780,by decide⟩) := by
  have hs : atomSpan ⟨1780,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1780,by decide⟩ = (⟨3480161921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1780,by decide⟩ = (⟨41246731,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1780_0_0j0
  · exact n1780_0_0j1
  · exact n1780_0_0j2
  · exact n1780_0_0j3
  · exact n1780_0_0j4
  · exact n1780_0_0j5
  · exact n1780_0_0j6
  · exact n1780_0_0j7
  · exact n1780_0_0j8
  · exact n1780_0_0j9
  · exact n1780_0_0j10
private theorem n1781_0_0j0 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t0
private theorem n1781_0_0j1 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t1
private theorem n1781_0_0j2 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t2
private theorem n1781_0_0j3 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t3
private theorem n1781_0_0j5 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t5
private theorem n1781_0_0j6 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1781_0_0v (fun _ => activeSpan122) n1781_0_0t6
private theorem n1781_0_0j7 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t7
private theorem n1781_0_0j8 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t8
private theorem n1781_0_0j9 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1781_0_0v (by simp) n1781_0_0t9
private theorem n1781_0_0j4 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1781_valid endpointValue1782_valid endpointPass1781_4
private theorem n1781_0_0j10 : SpanFeatureComponent (atomOwner ⟨1781,by decide⟩) 122 (⟨41246731,67108864,by decide,by decide⟩ : ℚ) (⟨3319,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1781_valid endpointValue1782_valid endpointPass1781_10
theorem atomReplay1781 : Numerics.SpanFeatureBounds (atomOwner ⟨1781,by decide⟩) (atomSpan ⟨1781,by decide⟩) (atomLeft ⟨1781,by decide⟩) (atomRight ⟨1781,by decide⟩) := by
  have hs : atomSpan ⟨1781,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1781,by decide⟩ = (⟨41246731,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1781,by decide⟩ = (⟨3319,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1781_0_0j0
  · exact n1781_0_0j1
  · exact n1781_0_0j2
  · exact n1781_0_0j3
  · exact n1781_0_0j4
  · exact n1781_0_0j5
  · exact n1781_0_0j6
  · exact n1781_0_0j7
  · exact n1781_0_0j8
  · exact n1781_0_0j9
  · exact n1781_0_0j10
private theorem n1782_0_0j0 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t0
private theorem n1782_0_0j1 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t1
private theorem n1782_0_0j2 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t2
private theorem n1782_0_0j3 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t3
private theorem n1782_0_0j5 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t5
private theorem n1782_0_0j6 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1782_0_0v (fun _ => activeSpan122) n1782_0_0t6
private theorem n1782_0_0j7 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t7
private theorem n1782_0_0j8 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t8
private theorem n1782_0_0j9 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1782_0_0v (by simp) n1782_0_0t9
private theorem n1782_0_0j4 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1782_valid endpointValue1783_valid endpointPass1782_4
private theorem n1782_0_0j10 : SpanFeatureComponent (atomOwner ⟨1782,by decide⟩) 122 (⟨3319,5400,by decide,by decide⟩ : ℚ) (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1782_valid endpointValue1783_valid endpointPass1782_10
theorem atomReplay1782 : Numerics.SpanFeatureBounds (atomOwner ⟨1782,by decide⟩) (atomSpan ⟨1782,by decide⟩) (atomLeft ⟨1782,by decide⟩) (atomRight ⟨1782,by decide⟩) := by
  have hs : atomSpan ⟨1782,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1782,by decide⟩ = (⟨3319,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1782,by decide⟩ = (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1782_0_0j0
  · exact n1782_0_0j1
  · exact n1782_0_0j2
  · exact n1782_0_0j3
  · exact n1782_0_0j4
  · exact n1782_0_0j5
  · exact n1782_0_0j6
  · exact n1782_0_0j7
  · exact n1782_0_0j8
  · exact n1782_0_0j9
  · exact n1782_0_0j10
private theorem n1783_0_0j0 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t0
private theorem n1783_0_0j1 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t1
private theorem n1783_0_0j2 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t2
private theorem n1783_0_0j3 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t3
private theorem n1783_0_0j5 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t5
private theorem n1783_0_0j6 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1783_0_0v (fun _ => activeSpan122) n1783_0_0t6
private theorem n1783_0_0j7 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t7
private theorem n1783_0_0j8 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t8
private theorem n1783_0_0j9 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1783_0_0v (by simp) n1783_0_0t9
private theorem n1783_0_0j4 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1783_valid endpointValue1784_valid endpointPass1783_4
private theorem n1783_0_0j10 : SpanFeatureComponent (atomOwner ⟨1783,by decide⟩) 122 (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) (⟨128899437,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1783_valid endpointValue1784_valid endpointPass1783_10
theorem atomReplay1783 : Numerics.SpanFeatureBounds (atomOwner ⟨1783,by decide⟩) (atomSpan ⟨1783,by decide⟩) (atomLeft ⟨1783,by decide⟩) (atomRight ⟨1783,by decide⟩) := by
  have hs : atomSpan ⟨1783,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1783,by decide⟩ = (⟨27842034943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1783,by decide⟩ = (⟨128899437,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1783_0_0j0
  · exact n1783_0_0j1
  · exact n1783_0_0j2
  · exact n1783_0_0j3
  · exact n1783_0_0j4
  · exact n1783_0_0j5
  · exact n1783_0_0j6
  · exact n1783_0_0j7
  · exact n1783_0_0j8
  · exact n1783_0_0j9
  · exact n1783_0_0j10
private theorem n1784_0_0j0 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t0
private theorem n1784_0_0j1 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t1
private theorem n1784_0_0j2 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t2
private theorem n1784_0_0j3 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t3
private theorem n1784_0_0j5 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t5
private theorem n1784_0_0j6 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1784_0_0v (fun _ => activeSpan122) n1784_0_0t6
private theorem n1784_0_0j7 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t7
private theorem n1784_0_0j8 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t8
private theorem n1784_0_0j9 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1784_0_0v (by simp) n1784_0_0t9
private theorem n1784_0_0j4 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1784_valid endpointValue1785_valid endpointPass1784_4
private theorem n1784_0_0j10 : SpanFeatureComponent (atomOwner ⟨1784,by decide⟩) 122 (⟨128899437,209715200,by decide,by decide⟩ : ℚ) (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1784_valid endpointValue1785_valid endpointPass1784_10
theorem atomReplay1784 : Numerics.SpanFeatureBounds (atomOwner ⟨1784,by decide⟩) (atomSpan ⟨1784,by decide⟩) (atomLeft ⟨1784,by decide⟩) (atomRight ⟨1784,by decide⟩) := by
  have hs : atomSpan ⟨1784,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1784,by decide⟩ = (⟨128899437,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1784,by decide⟩ = (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1784_0_0j0
  · exact n1784_0_0j1
  · exact n1784_0_0j2
  · exact n1784_0_0j3
  · exact n1784_0_0j4
  · exact n1784_0_0j5
  · exact n1784_0_0j6
  · exact n1784_0_0j7
  · exact n1784_0_0j8
  · exact n1784_0_0j9
  · exact n1784_0_0j10
private theorem n1785_0_0j0 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t0
private theorem n1785_0_0j1 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t1
private theorem n1785_0_0j2 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t2
private theorem n1785_0_0j3 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t3
private theorem n1785_0_0j5 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t5
private theorem n1785_0_0j6 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1785_0_0v (fun _ => activeSpan122) n1785_0_0t6
private theorem n1785_0_0j7 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t7
private theorem n1785_0_0j8 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t8
private theorem n1785_0_0j9 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1785_0_0v (by simp) n1785_0_0t9
private theorem n1785_0_0j4 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1785_valid endpointValue1786_valid endpointPass1785_4
private theorem n1785_0_0j10 : SpanFeatureComponent (atomOwner ⟨1785,by decide⟩) 122 (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) (⟨87008627,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1785_valid endpointValue1786_valid endpointPass1785_10
theorem atomReplay1785 : Numerics.SpanFeatureBounds (atomOwner ⟨1785,by decide⟩) (atomSpan ⟨1785,by decide⟩) (atomLeft ⟨1785,by decide⟩) (atomRight ⟨1785,by decide⟩) := by
  have hs : atomSpan ⟨1785,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1785,by decide⟩ = (⟨27842520293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1785,by decide⟩ = (⟨87008627,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1785_0_0j0
  · exact n1785_0_0j1
  · exact n1785_0_0j2
  · exact n1785_0_0j3
  · exact n1785_0_0j4
  · exact n1785_0_0j5
  · exact n1785_0_0j6
  · exact n1785_0_0j7
  · exact n1785_0_0j8
  · exact n1785_0_0j9
  · exact n1785_0_0j10
private theorem n1786_0_0j0 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t0
private theorem n1786_0_0j1 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t1
private theorem n1786_0_0j2 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t2
private theorem n1786_0_0j3 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t3
private theorem n1786_0_0j5 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t5
private theorem n1786_0_0j6 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1786_0_0v (fun _ => activeSpan122) n1786_0_0t6
private theorem n1786_0_0j7 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t7
private theorem n1786_0_0j8 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t8
private theorem n1786_0_0j9 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1786_0_0v (by simp) n1786_0_0t9
private theorem n1786_0_0j4 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1786_valid endpointValue1787_valid endpointPass1786_4
private theorem n1786_0_0j10 : SpanFeatureComponent (atomOwner ⟨1786,by decide⟩) 122 (⟨87008627,141557760,by decide,by decide⟩ : ℚ) (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1786_valid endpointValue1787_valid endpointPass1786_10
theorem atomReplay1786 : Numerics.SpanFeatureBounds (atomOwner ⟨1786,by decide⟩) (atomSpan ⟨1786,by decide⟩) (atomLeft ⟨1786,by decide⟩) (atomRight ⟨1786,by decide⟩) := by
  have hs : atomSpan ⟨1786,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1786,by decide⟩ = (⟨87008627,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1786,by decide⟩ = (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1786_0_0j0
  · exact n1786_0_0j1
  · exact n1786_0_0j2
  · exact n1786_0_0j3
  · exact n1786_0_0j4
  · exact n1786_0_0j5
  · exact n1786_0_0j6
  · exact n1786_0_0j7
  · exact n1786_0_0j8
  · exact n1786_0_0j9
  · exact n1786_0_0j10
private theorem n1787_0_0j0 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t0
private theorem n1787_0_0j1 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t1
private theorem n1787_0_0j2 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t2
private theorem n1787_0_0j3 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t3
private theorem n1787_0_0j5 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t5
private theorem n1787_0_0j6 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1787_0_0v (fun _ => activeSpan122) n1787_0_0t6
private theorem n1787_0_0j7 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t7
private theorem n1787_0_0j8 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t8
private theorem n1787_0_0j9 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1787_0_0v (by simp) n1787_0_0t9
private theorem n1787_0_0j4 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1787_valid endpointValue1788_valid endpointPass1787_4
private theorem n1787_0_0j10 : SpanFeatureComponent (atomOwner ⟨1787,by decide⟩) 122 (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1787_valid endpointValue1788_valid endpointPass1787_10
theorem atomReplay1787 : Numerics.SpanFeatureBounds (atomOwner ⟨1787,by decide⟩) (atomSpan ⟨1787,by decide⟩) (atomLeft ⟨1787,by decide⟩) (atomRight ⟨1787,by decide⟩) := by
  have hs : atomSpan ⟨1787,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1787,by decide⟩ = (⟨1031222201,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1787,by decide⟩ = (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1787_0_0j0
  · exact n1787_0_0j1
  · exact n1787_0_0j2
  · exact n1787_0_0j3
  · exact n1787_0_0j4
  · exact n1787_0_0j5
  · exact n1787_0_0j6
  · exact n1787_0_0j7
  · exact n1787_0_0j8
  · exact n1787_0_0j9
  · exact n1787_0_0j10
private theorem n1788_0_0j0 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t0
private theorem n1788_0_0j1 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t1
private theorem n1788_0_0j2 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t2
private theorem n1788_0_0j3 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t3
private theorem n1788_0_0j5 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t5
private theorem n1788_0_0j6 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1788_0_0v (fun _ => activeSpan122) n1788_0_0t6
private theorem n1788_0_0j7 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t7
private theorem n1788_0_0j8 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t8
private theorem n1788_0_0j9 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1788_0_0v (by simp) n1788_0_0t9
private theorem n1788_0_0j4 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1788_valid endpointValue1789_valid endpointPass1788_4
private theorem n1788_0_0j10 : SpanFeatureComponent (atomOwner ⟨1788,by decide⟩) 122 (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1788_valid endpointValue1789_valid endpointPass1788_10
theorem atomReplay1788 : Numerics.SpanFeatureBounds (atomOwner ⟨1788,by decide⟩) (atomSpan ⟨1788,by decide⟩) (atomLeft ⟨1788,by decide⟩) (atomRight ⟨1788,by decide⟩) := by
  have hs : atomSpan ⟨1788,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1788,by decide⟩ = (⟨3480404581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1788,by decide⟩ = (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1788_0_0j0
  · exact n1788_0_0j1
  · exact n1788_0_0j2
  · exact n1788_0_0j3
  · exact n1788_0_0j4
  · exact n1788_0_0j5
  · exact n1788_0_0j6
  · exact n1788_0_0j7
  · exact n1788_0_0j8
  · exact n1788_0_0j9
  · exact n1788_0_0j10
private theorem n1789_0_0j0 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t0
private theorem n1789_0_0j1 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t1
private theorem n1789_0_0j2 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t2
private theorem n1789_0_0j3 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t3
private theorem n1789_0_0j5 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t5
private theorem n1789_0_0j6 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1789_0_0v (fun _ => activeSpan122) n1789_0_0t6
private theorem n1789_0_0j7 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t7
private theorem n1789_0_0j8 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t8
private theorem n1789_0_0j9 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1789_0_0v (by simp) n1789_0_0t9
private theorem n1789_0_0j4 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1789_valid endpointValue1790_valid endpointPass1789_4
private theorem n1789_0_0j10 : SpanFeatureComponent (atomOwner ⟨1789,by decide⟩) 122 (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) (⟨2014157,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1789_valid endpointValue1790_valid endpointPass1789_10
theorem atomReplay1789 : Numerics.SpanFeatureBounds (atomOwner ⟨1789,by decide⟩) (atomSpan ⟨1789,by decide⟩) (atomLeft ⟨1789,by decide⟩) (atomRight ⟨1789,by decide⟩) := by
  have hs : atomSpan ⟨1789,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1789,by decide⟩ = (⟨27843472297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1789,by decide⟩ = (⟨2014157,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1789_0_0j0
  · exact n1789_0_0j1
  · exact n1789_0_0j2
  · exact n1789_0_0j3
  · exact n1789_0_0j4
  · exact n1789_0_0j5
  · exact n1789_0_0j6
  · exact n1789_0_0j7
  · exact n1789_0_0j8
  · exact n1789_0_0j9
  · exact n1789_0_0j10
private theorem n1790_0_0j0 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t0
private theorem n1790_0_0j1 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t1
private theorem n1790_0_0j2 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t2
private theorem n1790_0_0j3 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t3
private theorem n1790_0_0j5 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t5
private theorem n1790_0_0j6 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1790_0_0v (fun _ => activeSpan122) n1790_0_0t6
private theorem n1790_0_0j7 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t7
private theorem n1790_0_0j8 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t8
private theorem n1790_0_0j9 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1790_0_0v (by simp) n1790_0_0t9
private theorem n1790_0_0j4 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1790_valid endpointValue1791_valid endpointPass1790_4
private theorem n1790_0_0j10 : SpanFeatureComponent (atomOwner ⟨1790,by decide⟩) 122 (⟨2014157,3276800,by decide,by decide⟩ : ℚ) (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1790_valid endpointValue1791_valid endpointPass1790_10
theorem atomReplay1790 : Numerics.SpanFeatureBounds (atomOwner ⟨1790,by decide⟩) (atomSpan ⟨1790,by decide⟩) (atomLeft ⟨1790,by decide⟩) (atomRight ⟨1790,by decide⟩) := by
  have hs : atomSpan ⟨1790,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1790,by decide⟩ = (⟨2014157,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1790,by decide⟩ = (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1790_0_0j0
  · exact n1790_0_0j1
  · exact n1790_0_0j2
  · exact n1790_0_0j3
  · exact n1790_0_0j4
  · exact n1790_0_0j5
  · exact n1790_0_0j6
  · exact n1790_0_0j7
  · exact n1790_0_0j8
  · exact n1790_0_0j9
  · exact n1790_0_0j10
private theorem n1791_0_0j0 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t0
private theorem n1791_0_0j1 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t1
private theorem n1791_0_0j2 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t2
private theorem n1791_0_0j3 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t3
private theorem n1791_0_0j5 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t5
private theorem n1791_0_0j6 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1791_0_0v (fun _ => activeSpan122) n1791_0_0t6
private theorem n1791_0_0j7 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t7
private theorem n1791_0_0j8 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t8
private theorem n1791_0_0j9 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1791_0_0v (by simp) n1791_0_0t9
private theorem n1791_0_0j4 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1791_valid endpointValue1792_valid endpointPass1791_4
private theorem n1791_0_0j10 : SpanFeatureComponent (atomOwner ⟨1791,by decide⟩) 122 (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1791_valid endpointValue1792_valid endpointPass1791_10
theorem atomReplay1791 : Numerics.SpanFeatureBounds (atomOwner ⟨1791,by decide⟩) (atomSpan ⟨1791,by decide⟩) (atomLeft ⟨1791,by decide⟩) (atomRight ⟨1791,by decide⟩) := by
  have hs : atomSpan ⟨1791,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1791,by decide⟩ = (⟨5568787771,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1791,by decide⟩ = (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1791_0_0j0
  · exact n1791_0_0j1
  · exact n1791_0_0j2
  · exact n1791_0_0j3
  · exact n1791_0_0j4
  · exact n1791_0_0j5
  · exact n1791_0_0j6
  · exact n1791_0_0j7
  · exact n1791_0_0j8
  · exact n1791_0_0j9
  · exact n1791_0_0j10

theorem replayPart55 : CoversIndices AtomReplayed 1760 1792 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1760 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1760
  · intro h
    exact atomReplay1761
  · intro h
    exact atomReplay1762
  · intro h
    exact atomReplay1763
  · intro h
    exact atomReplay1764
  · intro h
    exact atomReplay1765
  · intro h
    exact atomReplay1766
  · intro h
    exact atomReplay1767
  · intro h
    exact atomReplay1768
  · intro h
    exact atomReplay1769
  · intro h
    exact atomReplay1770
  · intro h
    exact atomReplay1771
  · intro h
    exact atomReplay1772
  · intro h
    exact atomReplay1773
  · intro h
    exact atomReplay1774
  · intro h
    exact atomReplay1775
  · intro h
    exact atomReplay1776
  · intro h
    exact atomReplay1777
  · intro h
    exact atomReplay1778
  · intro h
    exact atomReplay1779
  · intro h
    exact atomReplay1780
  · intro h
    exact atomReplay1781
  · intro h
    exact atomReplay1782
  · intro h
    exact atomReplay1783
  · intro h
    exact atomReplay1784
  · intro h
    exact atomReplay1785
  · intro h
    exact atomReplay1786
  · intro h
    exact atomReplay1787
  · intro h
    exact atomReplay1788
  · intro h
    exact atomReplay1789
  · intro h
    exact atomReplay1790
  · intro h
    exact atomReplay1791
end Frankl.CertificateFeature
