import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part242
import Frankl.CertificateFeatureReplay.Part240
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7744_0_0j0 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t0
private theorem n7744_0_0j1 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t1
private theorem n7744_0_0j2 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t2
private theorem n7744_0_0j3 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t3
private theorem n7744_0_0j5 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t5
private theorem n7744_0_0j6 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7744_0_0v (fun _ => activeSpan132) n7744_0_0t6
private theorem n7744_0_0j7 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t7
private theorem n7744_0_0j8 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t8
private theorem n7744_0_0j9 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7744_0_0v (by simp) n7744_0_0t9
private theorem n7744_0_0j4 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7744_valid endpointValue7745_valid endpointPass7744_4
private theorem n7744_0_0j10 : SpanFeatureComponent (atomOwner ⟨7744,by decide⟩) 132 (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7744_valid endpointValue7745_valid endpointPass7744_10
theorem atomReplay7744 : Numerics.SpanFeatureBounds (atomOwner ⟨7744,by decide⟩) (atomSpan ⟨7744,by decide⟩) (atomLeft ⟨7744,by decide⟩) (atomRight ⟨7744,by decide⟩) := by
  have hs : atomSpan ⟨7744,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7744,by decide⟩ = (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7744,by decide⟩ = (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7744_0_0j0
  · exact n7744_0_0j1
  · exact n7744_0_0j2
  · exact n7744_0_0j3
  · exact n7744_0_0j4
  · exact n7744_0_0j5
  · exact n7744_0_0j6
  · exact n7744_0_0j7
  · exact n7744_0_0j8
  · exact n7744_0_0j9
  · exact n7744_0_0j10
private theorem n7745_0_0j0 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t0
private theorem n7745_0_0j1 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t1
private theorem n7745_0_0j2 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t2
private theorem n7745_0_0j3 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t3
private theorem n7745_0_0j5 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t5
private theorem n7745_0_0j6 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7745_0_0v (fun _ => activeSpan132) n7745_0_0t6
private theorem n7745_0_0j7 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t7
private theorem n7745_0_0j8 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t8
private theorem n7745_0_0j9 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7745_0_0v (by simp) n7745_0_0t9
private theorem n7745_0_0j4 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7745_valid endpointValue7746_valid endpointPass7745_4
private theorem n7745_0_0j10 : SpanFeatureComponent (atomOwner ⟨7745,by decide⟩) 132 (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7745_valid endpointValue7746_valid endpointPass7745_10
theorem atomReplay7745 : Numerics.SpanFeatureBounds (atomOwner ⟨7745,by decide⟩) (atomSpan ⟨7745,by decide⟩) (atomLeft ⟨7745,by decide⟩) (atomRight ⟨7745,by decide⟩) := by
  have hs : atomSpan ⟨7745,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7745,by decide⟩ = (⟨750805963,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7745,by decide⟩ = (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7745_0_0j0
  · exact n7745_0_0j1
  · exact n7745_0_0j2
  · exact n7745_0_0j3
  · exact n7745_0_0j4
  · exact n7745_0_0j5
  · exact n7745_0_0j6
  · exact n7745_0_0j7
  · exact n7745_0_0j8
  · exact n7745_0_0j9
  · exact n7745_0_0j10
private theorem n7746_0_0j0 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t0
private theorem n7746_0_0j1 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t1
private theorem n7746_0_0j2 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t2
private theorem n7746_0_0j3 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t3
private theorem n7746_0_0j5 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t5
private theorem n7746_0_0j6 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7746_0_0v (fun _ => activeSpan132) n7746_0_0t6
private theorem n7746_0_0j7 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t7
private theorem n7746_0_0j8 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t8
private theorem n7746_0_0j9 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7746_0_0v (by simp) n7746_0_0t9
private theorem n7746_0_0j4 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7746_valid endpointValue7747_valid endpointPass7746_4
private theorem n7746_0_0j10 : SpanFeatureComponent (atomOwner ⟨7746,by decide⟩) 132 (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) (⟨469267307,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7746_valid endpointValue7747_valid endpointPass7746_10
theorem atomReplay7746 : Numerics.SpanFeatureBounds (atomOwner ⟨7746,by decide⟩) (atomSpan ⟨7746,by decide⟩) (atomLeft ⟨7746,by decide⟩) (atomRight ⟨7746,by decide⟩) := by
  have hs : atomSpan ⟨7746,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7746,by decide⟩ = (⟨1112321231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7746,by decide⟩ = (⟨469267307,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7746_0_0j0
  · exact n7746_0_0j1
  · exact n7746_0_0j2
  · exact n7746_0_0j3
  · exact n7746_0_0j4
  · exact n7746_0_0j5
  · exact n7746_0_0j6
  · exact n7746_0_0j7
  · exact n7746_0_0j8
  · exact n7746_0_0j9
  · exact n7746_0_0j10
private theorem n7747_0_0j0 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t0
private theorem n7747_0_0j1 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t1
private theorem n7747_0_0j2 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t2
private theorem n7747_0_0j3 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t3
private theorem n7747_0_0j5 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t5
private theorem n7747_0_0j6 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7747_0_0v (fun _ => activeSpan132) n7747_0_0t6
private theorem n7747_0_0j7 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t7
private theorem n7747_0_0j8 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t8
private theorem n7747_0_0j9 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7747_0_0v (by simp) n7747_0_0t9
private theorem n7747_0_0j4 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7747_valid endpointValue7748_valid endpointPass7747_4
private theorem n7747_0_0j10 : SpanFeatureComponent (atomOwner ⟨7747,by decide⟩) 132 (⟨469267307,707788800,by decide,by decide⟩ : ℚ) (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7747_valid endpointValue7748_valid endpointPass7747_10
theorem atomReplay7747 : Numerics.SpanFeatureBounds (atomOwner ⟨7747,by decide⟩) (atomSpan ⟨7747,by decide⟩) (atomLeft ⟨7747,by decide⟩) (atomRight ⟨7747,by decide⟩) := by
  have hs : atomSpan ⟨7747,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7747,by decide⟩ = (⟨469267307,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7747,by decide⟩ = (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7747_0_0j0
  · exact n7747_0_0j1
  · exact n7747_0_0j2
  · exact n7747_0_0j3
  · exact n7747_0_0j4
  · exact n7747_0_0j5
  · exact n7747_0_0j6
  · exact n7747_0_0j7
  · exact n7747_0_0j8
  · exact n7747_0_0j9
  · exact n7747_0_0j10
private theorem n7748_0_0j0 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t0
private theorem n7748_0_0j1 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t1
private theorem n7748_0_0j2 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t2
private theorem n7748_0_0j3 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t3
private theorem n7748_0_0j5 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t5
private theorem n7748_0_0j6 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7748_0_0v (fun _ => activeSpan132) n7748_0_0t6
private theorem n7748_0_0j7 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t7
private theorem n7748_0_0j8 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t8
private theorem n7748_0_0j9 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7748_0_0v (by simp) n7748_0_0t9
private theorem n7748_0_0j4 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7748_valid endpointValue7749_valid endpointPass7748_4
private theorem n7748_0_0j10 : SpanFeatureComponent (atomOwner ⟨7748,by decide⟩) 132 (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) (⟨139046183,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7748_valid endpointValue7749_valid endpointPass7748_10
theorem atomReplay7748 : Numerics.SpanFeatureBounds (atomOwner ⟨7748,by decide⟩) (atomSpan ⟨7748,by decide⟩) (atomLeft ⟨7748,by decide⟩) (atomRight ⟨7748,by decide⟩) := by
  have hs : atomSpan ⟨7748,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7748,by decide⟩ = (⟨30033541747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7748,by decide⟩ = (⟨139046183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7748_0_0j0
  · exact n7748_0_0j1
  · exact n7748_0_0j2
  · exact n7748_0_0j3
  · exact n7748_0_0j4
  · exact n7748_0_0j5
  · exact n7748_0_0j6
  · exact n7748_0_0j7
  · exact n7748_0_0j8
  · exact n7748_0_0j9
  · exact n7748_0_0j10
private theorem n7749_0_0j0 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t0
private theorem n7749_0_0j1 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t1
private theorem n7749_0_0j2 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t2
private theorem n7749_0_0j3 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t3
private theorem n7749_0_0j5 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t5
private theorem n7749_0_0j6 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7749_0_0v (fun _ => activeSpan132) n7749_0_0t6
private theorem n7749_0_0j7 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t7
private theorem n7749_0_0j8 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t8
private theorem n7749_0_0j9 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7749_0_0v (by simp) n7749_0_0t9
private theorem n7749_0_0j4 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7749_valid endpointValue7750_valid endpointPass7749_4
private theorem n7749_0_0j10 : SpanFeatureComponent (atomOwner ⟨7749,by decide⟩) 132 (⟨139046183,209715200,by decide,by decide⟩ : ℚ) (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7749_valid endpointValue7750_valid endpointPass7749_10
theorem atomReplay7749 : Numerics.SpanFeatureBounds (atomOwner ⟨7749,by decide⟩) (atomSpan ⟨7749,by decide⟩) (atomLeft ⟨7749,by decide⟩) (atomRight ⟨7749,by decide⟩) := by
  have hs : atomSpan ⟨7749,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7749,by decide⟩ = (⟨139046183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7749,by decide⟩ = (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7749_0_0j0
  · exact n7749_0_0j1
  · exact n7749_0_0j2
  · exact n7749_0_0j3
  · exact n7749_0_0j4
  · exact n7749_0_0j5
  · exact n7749_0_0j6
  · exact n7749_0_0j7
  · exact n7749_0_0j8
  · exact n7749_0_0j9
  · exact n7749_0_0j10
private theorem n7750_0_0j0 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t0
private theorem n7750_0_0j1 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t1
private theorem n7750_0_0j2 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t2
private theorem n7750_0_0j3 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t3
private theorem n7750_0_0j5 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t5
private theorem n7750_0_0j6 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7750_0_0v (fun _ => activeSpan132) n7750_0_0t6
private theorem n7750_0_0j7 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t7
private theorem n7750_0_0j8 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t8
private theorem n7750_0_0j9 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7750_0_0v (by simp) n7750_0_0t9
private theorem n7750_0_0j4 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7750_valid endpointValue7751_valid endpointPass7750_4
private theorem n7750_0_0j10 : SpanFeatureComponent (atomOwner ⟨7750,by decide⟩) 132 (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) (⟨58661801,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7750_valid endpointValue7751_valid endpointPass7750_10
theorem atomReplay7750 : Numerics.SpanFeatureBounds (atomOwner ⟨7750,by decide⟩) (atomSpan ⟨7750,by decide⟩) (atomLeft ⟨7750,by decide⟩) (atomRight ⟨7750,by decide⟩) := by
  have hs : atomSpan ⟨7750,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7750,by decide⟩ = (⟨6006881797,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7750,by decide⟩ = (⟨58661801,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7750_0_0j0
  · exact n7750_0_0j1
  · exact n7750_0_0j2
  · exact n7750_0_0j3
  · exact n7750_0_0j4
  · exact n7750_0_0j5
  · exact n7750_0_0j6
  · exact n7750_0_0j7
  · exact n7750_0_0j8
  · exact n7750_0_0j9
  · exact n7750_0_0j10
private theorem n7751_0_0j0 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t0
private theorem n7751_0_0j1 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t1
private theorem n7751_0_0j2 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t2
private theorem n7751_0_0j3 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t3
private theorem n7751_0_0j5 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t5
private theorem n7751_0_0j6 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7751_0_0v (fun _ => activeSpan132) n7751_0_0t6
private theorem n7751_0_0j7 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t7
private theorem n7751_0_0j8 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t8
private theorem n7751_0_0j9 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7751_0_0v (by simp) n7751_0_0t9
private theorem n7751_0_0j4 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7751_valid endpointValue7752_valid endpointPass7751_4
private theorem n7751_0_0j10 : SpanFeatureComponent (atomOwner ⟨7751,by decide⟩) 132 (⟨58661801,88473600,by decide,by decide⟩ : ℚ) (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7751_valid endpointValue7752_valid endpointPass7751_10
theorem atomReplay7751 : Numerics.SpanFeatureBounds (atomOwner ⟨7751,by decide⟩) (atomSpan ⟨7751,by decide⟩) (atomLeft ⟨7751,by decide⟩) (atomRight ⟨7751,by decide⟩) := by
  have hs : atomSpan ⟨7751,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7751,by decide⟩ = (⟨58661801,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7751,by decide⟩ = (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7751_0_0j0
  · exact n7751_0_0j1
  · exact n7751_0_0j2
  · exact n7751_0_0j3
  · exact n7751_0_0j4
  · exact n7751_0_0j5
  · exact n7751_0_0j6
  · exact n7751_0_0j7
  · exact n7751_0_0j8
  · exact n7751_0_0j9
  · exact n7751_0_0j10
private theorem n7752_0_0j0 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t0
private theorem n7752_0_0j1 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t1
private theorem n7752_0_0j2 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t2
private theorem n7752_0_0j3 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t3
private theorem n7752_0_0j5 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t5
private theorem n7752_0_0j6 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7752_0_0v (fun _ => activeSpan132) n7752_0_0t6
private theorem n7752_0_0j7 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t7
private theorem n7752_0_0j8 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t8
private theorem n7752_0_0j9 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7752_0_0v (by simp) n7752_0_0t9
private theorem n7752_0_0j4 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7752_valid endpointValue7753_valid endpointPass7752_4
private theorem n7752_0_0j10 : SpanFeatureComponent (atomOwner ⟨7752,by decide⟩) 132 (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7752_valid endpointValue7753_valid endpointPass7752_10
theorem atomReplay7752 : Numerics.SpanFeatureBounds (atomOwner ⟨7752,by decide⟩) (atomSpan ⟨7752,by decide⟩) (atomLeft ⟨7752,by decide⟩) (atomRight ⟨7752,by decide⟩) := by
  have hs : atomSpan ⟨7752,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7752,by decide⟩ = (⟨1112417589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7752,by decide⟩ = (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7752_0_0j0
  · exact n7752_0_0j1
  · exact n7752_0_0j2
  · exact n7752_0_0j3
  · exact n7752_0_0j4
  · exact n7752_0_0j5
  · exact n7752_0_0j6
  · exact n7752_0_0j7
  · exact n7752_0_0j8
  · exact n7752_0_0j9
  · exact n7752_0_0j10
private theorem n7753_0_0j0 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t0
private theorem n7753_0_0j1 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t1
private theorem n7753_0_0j2 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t2
private theorem n7753_0_0j3 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t3
private theorem n7753_0_0j5 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t5
private theorem n7753_0_0j6 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7753_0_0v (fun _ => activeSpan132) n7753_0_0t6
private theorem n7753_0_0j7 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t7
private theorem n7753_0_0j8 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t8
private theorem n7753_0_0j9 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7753_0_0v (by simp) n7753_0_0t9
private theorem n7753_0_0j4 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7753_valid endpointValue7754_valid endpointPass7753_4
private theorem n7753_0_0j10 : SpanFeatureComponent (atomOwner ⟨7753,by decide⟩) 132 (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7753_valid endpointValue7754_valid endpointPass7753_10
theorem atomReplay7753 : Numerics.SpanFeatureBounds (atomOwner ⟨7753,by decide⟩) (atomSpan ⟨7753,by decide⟩) (atomLeft ⟨7753,by decide⟩) (atomRight ⟨7753,by decide⟩) := by
  have hs : atomSpan ⟨7753,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7753,by decide⟩ = (⟨3754463419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7753,by decide⟩ = (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7753_0_0j0
  · exact n7753_0_0j1
  · exact n7753_0_0j2
  · exact n7753_0_0j3
  · exact n7753_0_0j4
  · exact n7753_0_0j5
  · exact n7753_0_0j6
  · exact n7753_0_0j7
  · exact n7753_0_0j8
  · exact n7753_0_0j9
  · exact n7753_0_0j10
private theorem n7754_0_0j0 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t0
private theorem n7754_0_0j1 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t1
private theorem n7754_0_0j2 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t2
private theorem n7754_0_0j3 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t3
private theorem n7754_0_0j5 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t5
private theorem n7754_0_0j6 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7754_0_0v (fun _ => activeSpan132) n7754_0_0t6
private theorem n7754_0_0j7 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t7
private theorem n7754_0_0j8 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t8
private theorem n7754_0_0j9 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7754_0_0v (by simp) n7754_0_0t9
private theorem n7754_0_0j4 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7754_valid endpointValue7755_valid endpointPass7754_4
private theorem n7754_0_0j10 : SpanFeatureComponent (atomOwner ⟨7754,by decide⟩) 132 (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) (⟨695291,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7754_valid endpointValue7755_valid endpointPass7754_10
theorem atomReplay7754 : Numerics.SpanFeatureBounds (atomOwner ⟨7754,by decide⟩) (atomSpan ⟨7754,by decide⟩) (atomLeft ⟨7754,by decide⟩) (atomRight ⟨7754,by decide⟩) := by
  have hs : atomSpan ⟨7754,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7754,by decide⟩ = (⟨30036139453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7754,by decide⟩ = (⟨695291,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7754_0_0j0
  · exact n7754_0_0j1
  · exact n7754_0_0j2
  · exact n7754_0_0j3
  · exact n7754_0_0j4
  · exact n7754_0_0j5
  · exact n7754_0_0j6
  · exact n7754_0_0j7
  · exact n7754_0_0j8
  · exact n7754_0_0j9
  · exact n7754_0_0j10
private theorem n7755_0_0j0 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t0
private theorem n7755_0_0j1 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t1
private theorem n7755_0_0j2 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t2
private theorem n7755_0_0j3 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t3
private theorem n7755_0_0j5 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t5
private theorem n7755_0_0j6 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7755_0_0v (fun _ => activeSpan132) n7755_0_0t6
private theorem n7755_0_0j7 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t7
private theorem n7755_0_0j8 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t8
private theorem n7755_0_0j9 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7755_0_0v (by simp) n7755_0_0t9
private theorem n7755_0_0j4 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7755_valid endpointValue7756_valid endpointPass7755_4
private theorem n7755_0_0j10 : SpanFeatureComponent (atomOwner ⟨7755,by decide⟩) 132 (⟨695291,1048576,by decide,by decide⟩ : ℚ) (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7755_valid endpointValue7756_valid endpointPass7755_10
theorem atomReplay7755 : Numerics.SpanFeatureBounds (atomOwner ⟨7755,by decide⟩) (atomSpan ⟨7755,by decide⟩) (atomLeft ⟨7755,by decide⟩) (atomRight ⟨7755,by decide⟩) := by
  have hs : atomSpan ⟨7755,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7755,by decide⟩ = (⟨695291,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7755,by decide⟩ = (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7755_0_0j0
  · exact n7755_0_0j1
  · exact n7755_0_0j2
  · exact n7755_0_0j3
  · exact n7755_0_0j4
  · exact n7755_0_0j5
  · exact n7755_0_0j6
  · exact n7755_0_0j7
  · exact n7755_0_0j8
  · exact n7755_0_0j9
  · exact n7755_0_0j10
private theorem n7756_0_0j0 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t0
private theorem n7756_0_0j1 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t1
private theorem n7756_0_0j2 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t2
private theorem n7756_0_0j3 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t3
private theorem n7756_0_0j5 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t5
private theorem n7756_0_0j6 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7756_0_0v (fun _ => activeSpan132) n7756_0_0t6
private theorem n7756_0_0j7 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t7
private theorem n7756_0_0j8 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t8
private theorem n7756_0_0j9 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7756_0_0v (by simp) n7756_0_0t9
private theorem n7756_0_0j4 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7756_valid endpointValue7757_valid endpointPass7756_4
private theorem n7756_0_0j10 : SpanFeatureComponent (atomOwner ⟨7756,by decide⟩) 132 (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7756_valid endpointValue7757_valid endpointPass7756_10
theorem atomReplay7756 : Numerics.SpanFeatureBounds (atomOwner ⟨7756,by decide⟩) (atomSpan ⟨7756,by decide⟩) (atomLeft ⟨7756,by decide⟩) (atomRight ⟨7756,by decide⟩) := by
  have hs : atomSpan ⟨7756,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7756,by decide⟩ = (⟨30037002587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7756,by decide⟩ = (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7756_0_0j0
  · exact n7756_0_0j1
  · exact n7756_0_0j2
  · exact n7756_0_0j3
  · exact n7756_0_0j4
  · exact n7756_0_0j5
  · exact n7756_0_0j6
  · exact n7756_0_0j7
  · exact n7756_0_0j8
  · exact n7756_0_0j9
  · exact n7756_0_0j10
private theorem n7757_0_0j0 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t0
private theorem n7757_0_0j1 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t1
private theorem n7757_0_0j2 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t2
private theorem n7757_0_0j3 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t3
private theorem n7757_0_0j5 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t5
private theorem n7757_0_0j6 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7757_0_0v (fun _ => activeSpan132) n7757_0_0t6
private theorem n7757_0_0j7 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t7
private theorem n7757_0_0j8 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t8
private theorem n7757_0_0j9 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7757_0_0v (by simp) n7757_0_0t9
private theorem n7757_0_0j4 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7757_valid endpointValue7758_valid endpointPass7757_4
private theorem n7757_0_0j10 : SpanFeatureComponent (atomOwner ⟨7757,by decide⟩) 132 (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7757_valid endpointValue7758_valid endpointPass7757_10
theorem atomReplay7757 : Numerics.SpanFeatureBounds (atomOwner ⟨7757,by decide⟩) (atomSpan ⟨7757,by decide⟩) (atomLeft ⟨7757,by decide⟩) (atomRight ⟨7757,by decide⟩) := by
  have hs : atomSpan ⟨7757,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7757,by decide⟩ = (⟨3754679201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7757,by decide⟩ = (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7757_0_0j0
  · exact n7757_0_0j1
  · exact n7757_0_0j2
  · exact n7757_0_0j3
  · exact n7757_0_0j4
  · exact n7757_0_0j5
  · exact n7757_0_0j6
  · exact n7757_0_0j7
  · exact n7757_0_0j8
  · exact n7757_0_0j9
  · exact n7757_0_0j10
private theorem n7758_0_0j0 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t0
private theorem n7758_0_0j1 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t1
private theorem n7758_0_0j2 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t2
private theorem n7758_0_0j3 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t3
private theorem n7758_0_0j5 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t5
private theorem n7758_0_0j6 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7758_0_0v (fun _ => activeSpan132) n7758_0_0t6
private theorem n7758_0_0j7 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t7
private theorem n7758_0_0j8 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t8
private theorem n7758_0_0j9 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7758_0_0v (by simp) n7758_0_0t9
private theorem n7758_0_0j4 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7758_valid endpointValue7759_valid endpointPass7758_4
private theorem n7758_0_0j10 : SpanFeatureComponent (atomOwner ⟨7758,by decide⟩) 132 (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) (⟨114587,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7758_valid endpointValue7759_valid endpointPass7758_10
theorem atomReplay7758 : Numerics.SpanFeatureBounds (atomOwner ⟨7758,by decide⟩) (atomSpan ⟨7758,by decide⟩) (atomLeft ⟨7758,by decide⟩) (atomRight ⟨7758,by decide⟩) := by
  have hs : atomSpan ⟨7758,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7758,by decide⟩ = (⟨1112513491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7758,by decide⟩ = (⟨114587,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7758_0_0j0
  · exact n7758_0_0j1
  · exact n7758_0_0j2
  · exact n7758_0_0j3
  · exact n7758_0_0j4
  · exact n7758_0_0j5
  · exact n7758_0_0j6
  · exact n7758_0_0j7
  · exact n7758_0_0j8
  · exact n7758_0_0j9
  · exact n7758_0_0j10
private theorem n7759_0_0j0 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t0
private theorem n7759_0_0j1 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t1
private theorem n7759_0_0j2 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t2
private theorem n7759_0_0j3 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t3
private theorem n7759_0_0j5 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t5
private theorem n7759_0_0j6 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7759_0_0v (fun _ => activeSpan132) n7759_0_0t6
private theorem n7759_0_0j7 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t7
private theorem n7759_0_0j8 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t8
private theorem n7759_0_0j9 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7759_0_0v (by simp) n7759_0_0t9
private theorem n7759_0_0j4 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7759_valid endpointValue7760_valid endpointPass7759_4
private theorem n7759_0_0j10 : SpanFeatureComponent (atomOwner ⟨7759,by decide⟩) 132 (⟨114587,172800,by decide,by decide⟩ : ℚ) (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7759_valid endpointValue7760_valid endpointPass7759_10
theorem atomReplay7759 : Numerics.SpanFeatureBounds (atomOwner ⟨7759,by decide⟩) (atomSpan ⟨7759,by decide⟩) (atomLeft ⟨7759,by decide⟩) (atomRight ⟨7759,by decide⟩) := by
  have hs : atomSpan ⟨7759,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7759,by decide⟩ = (⟨114587,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7759,by decide⟩ = (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7759_0_0j0
  · exact n7759_0_0j1
  · exact n7759_0_0j2
  · exact n7759_0_0j3
  · exact n7759_0_0j4
  · exact n7759_0_0j5
  · exact n7759_0_0j6
  · exact n7759_0_0j7
  · exact n7759_0_0j8
  · exact n7759_0_0j9
  · exact n7759_0_0j10
private theorem n7760_0_0j0 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t0
private theorem n7760_0_0j1 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t1
private theorem n7760_0_0j2 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t2
private theorem n7760_0_0j3 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t3
private theorem n7760_0_0j5 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t5
private theorem n7760_0_0j6 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7760_0_0v (fun _ => activeSpan132) n7760_0_0t6
private theorem n7760_0_0j7 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t7
private theorem n7760_0_0j8 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t8
private theorem n7760_0_0j9 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7760_0_0v (by simp) n7760_0_0t9
private theorem n7760_0_0j4 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7760_valid endpointValue7761_valid endpointPass7760_4
private theorem n7760_0_0j10 : SpanFeatureComponent (atomOwner ⟨7760,by decide⟩) 132 (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) (⟨139070157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7760_valid endpointValue7761_valid endpointPass7760_10
theorem atomReplay7760 : Numerics.SpanFeatureBounds (atomOwner ⟨7760,by decide⟩) (atomSpan ⟨7760,by decide⟩) (atomLeft ⟨7760,by decide⟩) (atomRight ⟨7760,by decide⟩) := by
  have hs : atomSpan ⟨7760,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7760,by decide⟩ = (⟨6007744883,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7760,by decide⟩ = (⟨139070157,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7760_0_0j0
  · exact n7760_0_0j1
  · exact n7760_0_0j2
  · exact n7760_0_0j3
  · exact n7760_0_0j4
  · exact n7760_0_0j5
  · exact n7760_0_0j6
  · exact n7760_0_0j7
  · exact n7760_0_0j8
  · exact n7760_0_0j9
  · exact n7760_0_0j10
private theorem n7761_0_0j0 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t0
private theorem n7761_0_0j1 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t1
private theorem n7761_0_0j2 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t2
private theorem n7761_0_0j3 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t3
private theorem n7761_0_0j5 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t5
private theorem n7761_0_0j6 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7761_0_0v (fun _ => activeSpan132) n7761_0_0t6
private theorem n7761_0_0j7 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t7
private theorem n7761_0_0j8 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t8
private theorem n7761_0_0j9 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7761_0_0v (by simp) n7761_0_0t9
private theorem n7761_0_0j4 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7761_valid endpointValue7762_valid endpointPass7761_4
private theorem n7761_0_0j10 : SpanFeatureComponent (atomOwner ⟨7761,by decide⟩) 132 (⟨139070157,209715200,by decide,by decide⟩ : ℚ) (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7761_valid endpointValue7762_valid endpointPass7761_10
theorem atomReplay7761 : Numerics.SpanFeatureBounds (atomOwner ⟨7761,by decide⟩) (atomSpan ⟨7761,by decide⟩) (atomLeft ⟨7761,by decide⟩) (atomRight ⟨7761,by decide⟩) := by
  have hs : atomSpan ⟨7761,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7761,by decide⟩ = (⟨139070157,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7761,by decide⟩ = (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7761_0_0j0
  · exact n7761_0_0j1
  · exact n7761_0_0j2
  · exact n7761_0_0j3
  · exact n7761_0_0j4
  · exact n7761_0_0j5
  · exact n7761_0_0j6
  · exact n7761_0_0j7
  · exact n7761_0_0j8
  · exact n7761_0_0j9
  · exact n7761_0_0j10
private theorem n7762_0_0j0 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t0
private theorem n7762_0_0j1 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t1
private theorem n7762_0_0j2 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t2
private theorem n7762_0_0j3 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t3
private theorem n7762_0_0j5 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t5
private theorem n7762_0_0j6 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7762_0_0v (fun _ => activeSpan132) n7762_0_0t6
private theorem n7762_0_0j7 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t7
private theorem n7762_0_0j8 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t8
private theorem n7762_0_0j9 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7762_0_0v (by simp) n7762_0_0t9
private theorem n7762_0_0j4 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7762_valid endpointValue7763_valid endpointPass7762_4
private theorem n7762_0_0j10 : SpanFeatureComponent (atomOwner ⟨7762,by decide⟩) 132 (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) (⟨469375183,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7762_valid endpointValue7763_valid endpointPass7762_10
theorem atomReplay7762 : Numerics.SpanFeatureBounds (atomOwner ⟨7762,by decide⟩) (atomSpan ⟨7762,by decide⟩) (atomLeft ⟨7762,by decide⟩) (atomRight ⟨7762,by decide⟩) := by
  have hs : atomSpan ⟨7762,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7762,by decide⟩ = (⟨30039583013,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7762,by decide⟩ = (⟨469375183,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7762_0_0j0
  · exact n7762_0_0j1
  · exact n7762_0_0j2
  · exact n7762_0_0j3
  · exact n7762_0_0j4
  · exact n7762_0_0j5
  · exact n7762_0_0j6
  · exact n7762_0_0j7
  · exact n7762_0_0j8
  · exact n7762_0_0j9
  · exact n7762_0_0j10
private theorem n7763_0_0j0 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t0
private theorem n7763_0_0j1 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t1
private theorem n7763_0_0j2 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t2
private theorem n7763_0_0j3 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t3
private theorem n7763_0_0j5 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t5
private theorem n7763_0_0j6 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7763_0_0v (fun _ => activeSpan132) n7763_0_0t6
private theorem n7763_0_0j7 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t7
private theorem n7763_0_0j8 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t8
private theorem n7763_0_0j9 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7763_0_0v (by simp) n7763_0_0t9
private theorem n7763_0_0j4 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7763_valid endpointValue7764_valid endpointPass7763_4
private theorem n7763_0_0j10 : SpanFeatureComponent (atomOwner ⟨7763,by decide⟩) 132 (⟨469375183,707788800,by decide,by decide⟩ : ℚ) (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7763_valid endpointValue7764_valid endpointPass7763_10
theorem atomReplay7763 : Numerics.SpanFeatureBounds (atomOwner ⟨7763,by decide⟩) (atomSpan ⟨7763,by decide⟩) (atomLeft ⟨7763,by decide⟩) (atomRight ⟨7763,by decide⟩) := by
  have hs : atomSpan ⟨7763,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7763,by decide⟩ = (⟨469375183,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7763,by decide⟩ = (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7763_0_0j0
  · exact n7763_0_0j1
  · exact n7763_0_0j2
  · exact n7763_0_0j3
  · exact n7763_0_0j4
  · exact n7763_0_0j5
  · exact n7763_0_0j6
  · exact n7763_0_0j7
  · exact n7763_0_0j8
  · exact n7763_0_0j9
  · exact n7763_0_0j10
private theorem n7764_0_0j0 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t0
private theorem n7764_0_0j1 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t1
private theorem n7764_0_0j2 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t2
private theorem n7764_0_0j3 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t3
private theorem n7764_0_0j5 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t5
private theorem n7764_0_0j6 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7764_0_0v (fun _ => activeSpan132) n7764_0_0t6
private theorem n7764_0_0j7 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t7
private theorem n7764_0_0j8 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t8
private theorem n7764_0_0j9 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7764_0_0v (by simp) n7764_0_0t9
private theorem n7764_0_0j4 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7764_valid endpointValue7765_valid endpointPass7764_4
private theorem n7764_0_0j10 : SpanFeatureComponent (atomOwner ⟨7764,by decide⟩) 132 (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7764_valid endpointValue7765_valid endpointPass7764_10
theorem atomReplay7764 : Numerics.SpanFeatureBounds (atomOwner ⟨7764,by decide⟩) (atomSpan ⟨7764,by decide⟩) (atomLeft ⟨7764,by decide⟩) (atomRight ⟨7764,by decide⟩) := by
  have hs : atomSpan ⟨7764,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7764,by decide⟩ = (⟨1112608889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7764,by decide⟩ = (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7764_0_0j0
  · exact n7764_0_0j1
  · exact n7764_0_0j2
  · exact n7764_0_0j3
  · exact n7764_0_0j4
  · exact n7764_0_0j5
  · exact n7764_0_0j6
  · exact n7764_0_0j7
  · exact n7764_0_0j8
  · exact n7764_0_0j9
  · exact n7764_0_0j10
private theorem n7765_0_0j0 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t0
private theorem n7765_0_0j1 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t1
private theorem n7765_0_0j2 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t2
private theorem n7765_0_0j3 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t3
private theorem n7765_0_0j5 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t5
private theorem n7765_0_0j6 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7765_0_0v (fun _ => activeSpan132) n7765_0_0t6
private theorem n7765_0_0j7 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t7
private theorem n7765_0_0j8 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t8
private theorem n7765_0_0j9 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7765_0_0v (by simp) n7765_0_0t9
private theorem n7765_0_0j4 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7765_valid endpointValue7766_valid endpointPass7765_4
private theorem n7765_0_0j10 : SpanFeatureComponent (atomOwner ⟨7765,by decide⟩) 132 (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7765_valid endpointValue7766_valid endpointPass7765_10
theorem atomReplay7765 : Numerics.SpanFeatureBounds (atomOwner ⟨7765,by decide⟩) (atomSpan ⟨7765,by decide⟩) (atomLeft ⟨7765,by decide⟩) (atomRight ⟨7765,by decide⟩) := by
  have hs : atomSpan ⟨7765,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7765,by decide⟩ = (⟨751021697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7765,by decide⟩ = (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7765_0_0j0
  · exact n7765_0_0j1
  · exact n7765_0_0j2
  · exact n7765_0_0j3
  · exact n7765_0_0j4
  · exact n7765_0_0j5
  · exact n7765_0_0j6
  · exact n7765_0_0j7
  · exact n7765_0_0j8
  · exact n7765_0_0j9
  · exact n7765_0_0j10
private theorem n7766_0_0j0 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t0
private theorem n7766_0_0j1 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t1
private theorem n7766_0_0j2 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t2
private theorem n7766_0_0j3 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t3
private theorem n7766_0_0j5 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t5
private theorem n7766_0_0j6 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7766_0_0v (fun _ => activeSpan132) n7766_0_0t6
private theorem n7766_0_0j7 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t7
private theorem n7766_0_0j8 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t8
private theorem n7766_0_0j9 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7766_0_0v (by simp) n7766_0_0t9
private theorem n7766_0_0j4 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7766_valid endpointValue7767_valid endpointPass7766_4
private theorem n7766_0_0j10 : SpanFeatureComponent (atomOwner ⟨7766,by decide⟩) 132 (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) (⟨2173157,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7766_valid endpointValue7767_valid endpointPass7766_10
theorem atomReplay7766 : Numerics.SpanFeatureBounds (atomOwner ⟨7766,by decide⟩) (atomSpan ⟨7766,by decide⟩) (atomLeft ⟨7766,by decide⟩) (atomRight ⟨7766,by decide⟩) := by
  have hs : atomSpan ⟨7766,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7766,by decide⟩ = (⟨30041295337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7766,by decide⟩ = (⟨2173157,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7766_0_0j0
  · exact n7766_0_0j1
  · exact n7766_0_0j2
  · exact n7766_0_0j3
  · exact n7766_0_0j4
  · exact n7766_0_0j5
  · exact n7766_0_0j6
  · exact n7766_0_0j7
  · exact n7766_0_0j8
  · exact n7766_0_0j9
  · exact n7766_0_0j10
private theorem n7767_0_0j0 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t0
private theorem n7767_0_0j1 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t1
private theorem n7767_0_0j2 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t2
private theorem n7767_0_0j3 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t3
private theorem n7767_0_0j5 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t5
private theorem n7767_0_0j6 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7767_0_0v (fun _ => activeSpan132) n7767_0_0t6
private theorem n7767_0_0j7 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t7
private theorem n7767_0_0j8 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t8
private theorem n7767_0_0j9 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7767_0_0v (by simp) n7767_0_0t9
private theorem n7767_0_0j4 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7767_valid endpointValue7768_valid endpointPass7767_4
private theorem n7767_0_0j10 : SpanFeatureComponent (atomOwner ⟨7767,by decide⟩) 132 (⟨2173157,3276800,by decide,by decide⟩ : ℚ) (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7767_valid endpointValue7768_valid endpointPass7767_10
theorem atomReplay7767 : Numerics.SpanFeatureBounds (atomOwner ⟨7767,by decide⟩) (atomSpan ⟨7767,by decide⟩) (atomLeft ⟨7767,by decide⟩) (atomRight ⟨7767,by decide⟩) := by
  have hs : atomSpan ⟨7767,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7767,by decide⟩ = (⟨2173157,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7767,by decide⟩ = (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7767_0_0j0
  · exact n7767_0_0j1
  · exact n7767_0_0j2
  · exact n7767_0_0j3
  · exact n7767_0_0j4
  · exact n7767_0_0j5
  · exact n7767_0_0j6
  · exact n7767_0_0j7
  · exact n7767_0_0j8
  · exact n7767_0_0j9
  · exact n7767_0_0j10
private theorem n7768_0_0j0 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t0
private theorem n7768_0_0j1 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t1
private theorem n7768_0_0j2 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t2
private theorem n7768_0_0j3 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t3
private theorem n7768_0_0j5 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t5
private theorem n7768_0_0j6 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7768_0_0v (fun _ => activeSpan132) n7768_0_0t6
private theorem n7768_0_0j7 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t7
private theorem n7768_0_0j8 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t8
private theorem n7768_0_0j9 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7768_0_0v (by simp) n7768_0_0t9
private theorem n7768_0_0j4 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7768_valid endpointValue7769_valid endpointPass7768_4
private theorem n7768_0_0j10 : SpanFeatureComponent (atomOwner ⟨7768,by decide⟩) 132 (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7768_valid endpointValue7769_valid endpointPass7768_10
theorem atomReplay7768 : Numerics.SpanFeatureBounds (atomOwner ⟨7768,by decide⟩) (atomSpan ⟨7768,by decide⟩) (atomLeft ⟨7768,by decide⟩) (atomRight ⟨7768,by decide⟩) := by
  have hs : atomSpan ⟨7768,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7768,by decide⟩ = (⟨30042148967,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7768,by decide⟩ = (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7768_0_0j0
  · exact n7768_0_0j1
  · exact n7768_0_0j2
  · exact n7768_0_0j3
  · exact n7768_0_0j4
  · exact n7768_0_0j5
  · exact n7768_0_0j6
  · exact n7768_0_0j7
  · exact n7768_0_0j8
  · exact n7768_0_0j9
  · exact n7768_0_0j10
private theorem n7769_0_0j0 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t0
private theorem n7769_0_0j1 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t1
private theorem n7769_0_0j2 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t2
private theorem n7769_0_0j3 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t3
private theorem n7769_0_0j5 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t5
private theorem n7769_0_0j6 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7769_0_0v (fun _ => activeSpan132) n7769_0_0t6
private theorem n7769_0_0j7 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t7
private theorem n7769_0_0j8 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t8
private theorem n7769_0_0j9 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7769_0_0v (by simp) n7769_0_0t9
private theorem n7769_0_0j4 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7769_valid endpointValue7770_valid endpointPass7769_4
private theorem n7769_0_0j10 : SpanFeatureComponent (atomOwner ⟨7769,by decide⟩) 132 (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) (⟨222540747,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7769_valid endpointValue7770_valid endpointPass7769_10
theorem atomReplay7769 : Numerics.SpanFeatureBounds (atomOwner ⟨7769,by decide⟩) (atomSpan ⟨7769,by decide⟩) (atomLeft ⟨7769,by decide⟩) (atomRight ⟨7769,by decide⟩) := by
  have hs : atomSpan ⟨7769,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7769,by decide⟩ = (⟨3755321891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7769,by decide⟩ = (⟨222540747,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7769_0_0j0
  · exact n7769_0_0j1
  · exact n7769_0_0j2
  · exact n7769_0_0j3
  · exact n7769_0_0j4
  · exact n7769_0_0j5
  · exact n7769_0_0j6
  · exact n7769_0_0j7
  · exact n7769_0_0j8
  · exact n7769_0_0j9
  · exact n7769_0_0j10
private theorem n7770_0_0j0 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t0
private theorem n7770_0_0j1 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t1
private theorem n7770_0_0j2 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t2
private theorem n7770_0_0j3 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t3
private theorem n7770_0_0j5 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t5
private theorem n7770_0_0j6 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7770_0_0v (fun _ => activeSpan132) n7770_0_0t6
private theorem n7770_0_0j7 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t7
private theorem n7770_0_0j8 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t8
private theorem n7770_0_0j9 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7770_0_0v (by simp) n7770_0_0t9
private theorem n7770_0_0j4 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7770_valid endpointValue7771_valid endpointPass7770_4
private theorem n7770_0_0j10 : SpanFeatureComponent (atomOwner ⟨7770,by decide⟩) 132 (⟨222540747,335544320,by decide,by decide⟩ : ℚ) (⟨469428533,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7770_valid endpointValue7771_valid endpointPass7770_10
theorem atomReplay7770 : Numerics.SpanFeatureBounds (atomOwner ⟨7770,by decide⟩) (atomSpan ⟨7770,by decide⟩) (atomLeft ⟨7770,by decide⟩) (atomRight ⟨7770,by decide⟩) := by
  have hs : atomSpan ⟨7770,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7770,by decide⟩ = (⟨222540747,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7770,by decide⟩ = (⟨469428533,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7770_0_0j0
  · exact n7770_0_0j1
  · exact n7770_0_0j2
  · exact n7770_0_0j3
  · exact n7770_0_0j4
  · exact n7770_0_0j5
  · exact n7770_0_0j6
  · exact n7770_0_0j7
  · exact n7770_0_0j8
  · exact n7770_0_0j9
  · exact n7770_0_0j10
private theorem n7771_0_0j0 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t0
private theorem n7771_0_0j1 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t1
private theorem n7771_0_0j2 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t2
private theorem n7771_0_0j3 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t3
private theorem n7771_0_0j5 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t5
private theorem n7771_0_0j6 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7771_0_0v (fun _ => activeSpan132) n7771_0_0t6
private theorem n7771_0_0j7 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t7
private theorem n7771_0_0j8 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t8
private theorem n7771_0_0j9 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7771_0_0v (by simp) n7771_0_0t9
private theorem n7771_0_0j4 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7771_valid endpointValue7772_valid endpointPass7771_4
private theorem n7771_0_0j10 : SpanFeatureComponent (atomOwner ⟨7771,by decide⟩) 132 (⟨469428533,707788800,by decide,by decide⟩ : ℚ) (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7771_valid endpointValue7772_valid endpointPass7771_10
theorem atomReplay7771 : Numerics.SpanFeatureBounds (atomOwner ⟨7771,by decide⟩) (atomSpan ⟨7771,by decide⟩) (atomLeft ⟨7771,by decide⟩) (atomRight ⟨7771,by decide⟩) := by
  have hs : atomSpan ⟨7771,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7771,by decide⟩ = (⟨469428533,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7771,by decide⟩ = (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7771_0_0j0
  · exact n7771_0_0j1
  · exact n7771_0_0j2
  · exact n7771_0_0j3
  · exact n7771_0_0j4
  · exact n7771_0_0j5
  · exact n7771_0_0j6
  · exact n7771_0_0j7
  · exact n7771_0_0j8
  · exact n7771_0_0j9
  · exact n7771_0_0j10
private theorem n7772_0_0j0 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t0
private theorem n7772_0_0j1 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t1
private theorem n7772_0_0j2 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t2
private theorem n7772_0_0j3 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t3
private theorem n7772_0_0j5 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t5
private theorem n7772_0_0j6 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7772_0_0v (fun _ => activeSpan132) n7772_0_0t6
private theorem n7772_0_0j7 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t7
private theorem n7772_0_0j8 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t8
private theorem n7772_0_0j9 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7772_0_0v (by simp) n7772_0_0t9
private theorem n7772_0_0j4 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7772_valid endpointValue7773_valid endpointPass7772_4
private theorem n7772_0_0j10 : SpanFeatureComponent (atomOwner ⟨7772,by decide⟩) 132 (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) (⟨139093867,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7772_valid endpointValue7773_valid endpointPass7772_10
theorem atomReplay7772 : Numerics.SpanFeatureBounds (atomOwner ⟨7772,by decide⟩) (atomSpan ⟨7772,by decide⟩) (atomLeft ⟨7772,by decide⟩) (atomRight ⟨7772,by decide⟩) := by
  have hs : atomSpan ⟨7772,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7772,by decide⟩ = (⟨30043850923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7772,by decide⟩ = (⟨139093867,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7772_0_0j0
  · exact n7772_0_0j1
  · exact n7772_0_0j2
  · exact n7772_0_0j3
  · exact n7772_0_0j4
  · exact n7772_0_0j5
  · exact n7772_0_0j6
  · exact n7772_0_0j7
  · exact n7772_0_0j8
  · exact n7772_0_0j9
  · exact n7772_0_0j10
private theorem n7773_0_0j0 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t0
private theorem n7773_0_0j1 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t1
private theorem n7773_0_0j2 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t2
private theorem n7773_0_0j3 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t3
private theorem n7773_0_0j5 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t5
private theorem n7773_0_0j6 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7773_0_0v (fun _ => activeSpan132) n7773_0_0t6
private theorem n7773_0_0j7 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t7
private theorem n7773_0_0j8 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t8
private theorem n7773_0_0j9 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7773_0_0v (by simp) n7773_0_0t9
private theorem n7773_0_0j4 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7773_valid endpointValue7774_valid endpointPass7773_4
private theorem n7773_0_0j10 : SpanFeatureComponent (atomOwner ⟨7773,by decide⟩) 132 (⟨139093867,209715200,by decide,by decide⟩ : ℚ) (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7773_valid endpointValue7774_valid endpointPass7773_10
theorem atomReplay7773 : Numerics.SpanFeatureBounds (atomOwner ⟨7773,by decide⟩) (atomSpan ⟨7773,by decide⟩) (atomLeft ⟨7773,by decide⟩) (atomRight ⟨7773,by decide⟩) := by
  have hs : atomSpan ⟨7773,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7773,by decide⟩ = (⟨139093867,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7773,by decide⟩ = (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7773_0_0j0
  · exact n7773_0_0j1
  · exact n7773_0_0j2
  · exact n7773_0_0j3
  · exact n7773_0_0j4
  · exact n7773_0_0j5
  · exact n7773_0_0j6
  · exact n7773_0_0j7
  · exact n7773_0_0j8
  · exact n7773_0_0j9
  · exact n7773_0_0j10
private theorem n7774_0_0j0 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t0
private theorem n7774_0_0j1 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t1
private theorem n7774_0_0j2 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t2
private theorem n7774_0_0j3 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t3
private theorem n7774_0_0j5 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t5
private theorem n7774_0_0j6 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7774_0_0v (fun _ => activeSpan132) n7774_0_0t6
private theorem n7774_0_0j7 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t7
private theorem n7774_0_0j8 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t8
private theorem n7774_0_0j9 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7774_0_0v (by simp) n7774_0_0t9
private theorem n7774_0_0j4 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7774_valid endpointValue7775_valid endpointPass7774_4
private theorem n7774_0_0j10 : SpanFeatureComponent (atomOwner ⟨7774,by decide⟩) 132 (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) (⟨1467047,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7774_valid endpointValue7775_valid endpointPass7774_10
theorem atomReplay7774 : Numerics.SpanFeatureBounds (atomOwner ⟨7774,by decide⟩) (atomSpan ⟨7774,by decide⟩) (atomLeft ⟨7774,by decide⟩) (atomRight ⟨7774,by decide⟩) := by
  have hs : atomSpan ⟨7774,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7774,by decide⟩ = (⟨30044699153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7774,by decide⟩ = (⟨1467047,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7774_0_0j0
  · exact n7774_0_0j1
  · exact n7774_0_0j2
  · exact n7774_0_0j3
  · exact n7774_0_0j4
  · exact n7774_0_0j5
  · exact n7774_0_0j6
  · exact n7774_0_0j7
  · exact n7774_0_0j8
  · exact n7774_0_0j9
  · exact n7774_0_0j10
private theorem n7775_0_0j0 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t0
private theorem n7775_0_0j1 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t1
private theorem n7775_0_0j2 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t2
private theorem n7775_0_0j3 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t3
private theorem n7775_0_0j5 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t5
private theorem n7775_0_0j6 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7775_0_0v (fun _ => activeSpan132) n7775_0_0t6
private theorem n7775_0_0j7 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t7
private theorem n7775_0_0j8 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t8
private theorem n7775_0_0j9 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7775_0_0v (by simp) n7775_0_0t9
private theorem n7775_0_0j4 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7775_valid endpointValue7776_valid endpointPass7775_4
private theorem n7775_0_0j10 : SpanFeatureComponent (atomOwner ⟨7775,by decide⟩) 132 (⟨1467047,2211840,by decide,by decide⟩ : ℚ) (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7775_valid endpointValue7776_valid endpointPass7775_10
theorem atomReplay7775 : Numerics.SpanFeatureBounds (atomOwner ⟨7775,by decide⟩) (atomSpan ⟨7775,by decide⟩) (atomLeft ⟨7775,by decide⟩) (atomRight ⟨7775,by decide⟩) := by
  have hs : atomSpan ⟨7775,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7775,by decide⟩ = (⟨1467047,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7775,by decide⟩ = (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7775_0_0j0
  · exact n7775_0_0j1
  · exact n7775_0_0j2
  · exact n7775_0_0j3
  · exact n7775_0_0j4
  · exact n7775_0_0j5
  · exact n7775_0_0j6
  · exact n7775_0_0j7
  · exact n7775_0_0j8
  · exact n7775_0_0j9
  · exact n7775_0_0j10

theorem replayPart242 : CoversIndices AtomReplayed 7744 7776 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7744 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7744
  · intro h
    exact atomReplay7745
  · intro h
    exact atomReplay7746
  · intro h
    exact atomReplay7747
  · intro h
    exact atomReplay7748
  · intro h
    exact atomReplay7749
  · intro h
    exact atomReplay7750
  · intro h
    exact atomReplay7751
  · intro h
    exact atomReplay7752
  · intro h
    exact atomReplay7753
  · intro h
    exact atomReplay7754
  · intro h
    exact atomReplay7755
  · intro h
    exact atomReplay7756
  · intro h
    exact atomReplay7757
  · intro h
    exact atomReplay7758
  · intro h
    exact atomReplay7759
  · intro h
    exact atomReplay7760
  · intro h
    exact atomReplay7761
  · intro h
    exact atomReplay7762
  · intro h
    exact atomReplay7763
  · intro h
    exact atomReplay7764
  · intro h
    exact atomReplay7765
  · intro h
    exact atomReplay7766
  · intro h
    exact atomReplay7767
  · intro h
    exact atomReplay7768
  · intro h
    exact atomReplay7769
  · intro h
    exact atomReplay7770
  · intro h
    exact atomReplay7771
  · intro h
    exact atomReplay7772
  · intro h
    exact atomReplay7773
  · intro h
    exact atomReplay7774
  · intro h
    exact atomReplay7775
end Frankl.CertificateFeature
