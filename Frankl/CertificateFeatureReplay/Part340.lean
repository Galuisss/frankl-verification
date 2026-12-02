import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part340
import Frankl.CertificateFeatureReplay.Part338
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10880_0_0j0 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t0
private theorem n10880_0_0j1 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t1
private theorem n10880_0_0j2 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t2
private theorem n10880_0_0j3 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t3
private theorem n10880_0_0j5 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t5
private theorem n10880_0_0j6 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10880_0_0v (fun _ => activeSpan138) n10880_0_0t6
private theorem n10880_0_0j7 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t7
private theorem n10880_0_0j8 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t8
private theorem n10880_0_0j9 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10880_0_0v (by simp) n10880_0_0t9
private theorem n10880_0_0j4 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10880_valid endpointValue10881_valid endpointPass10880_4
private theorem n10880_0_0j10 : SpanFeatureComponent (atomOwner ⟨10880,by decide⟩) 138 (⟨488684197,707788800,by decide,by decide⟩ : ℚ) (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10880_valid endpointValue10881_valid endpointPass10880_10
theorem atomReplay10880 : Numerics.SpanFeatureBounds (atomOwner ⟨10880,by decide⟩) (atomSpan ⟨10880,by decide⟩) (atomLeft ⟨10880,by decide⟩) (atomRight ⟨10880,by decide⟩) := by
  have hs : atomSpan ⟨10880,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10880,by decide⟩ = (⟨488684197,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10880,by decide⟩ = (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10880_0_0j0
  · exact n10880_0_0j1
  · exact n10880_0_0j2
  · exact n10880_0_0j3
  · exact n10880_0_0j4
  · exact n10880_0_0j5
  · exact n10880_0_0j6
  · exact n10880_0_0j7
  · exact n10880_0_0j8
  · exact n10880_0_0j9
  · exact n10880_0_0j10
private theorem n10881_0_0j0 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t0
private theorem n10881_0_0j1 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t1
private theorem n10881_0_0j2 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t2
private theorem n10881_0_0j3 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t3
private theorem n10881_0_0j5 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t5
private theorem n10881_0_0j6 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10881_0_0v (fun _ => activeSpan138) n10881_0_0t6
private theorem n10881_0_0j7 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t7
private theorem n10881_0_0j8 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t8
private theorem n10881_0_0j9 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10881_0_0v (by simp) n10881_0_0t9
private theorem n10881_0_0j4 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10881_valid endpointValue10882_valid endpointPass10881_4
private theorem n10881_0_0j10 : SpanFeatureComponent (atomOwner ⟨10881,by decide⟩) 138 (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10881_valid endpointValue10882_valid endpointPass10881_10
theorem atomReplay10881 : Numerics.SpanFeatureBounds (atomOwner ⟨10881,by decide⟩) (atomSpan ⟨10881,by decide⟩) (atomLeft ⟨10881,by decide⟩) (atomRight ⟨10881,by decide⟩) := by
  have hs : atomSpan ⟨10881,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10881,by decide⟩ = (⟨1158372337,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10881,by decide⟩ = (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10881_0_0j0
  · exact n10881_0_0j1
  · exact n10881_0_0j2
  · exact n10881_0_0j3
  · exact n10881_0_0j4
  · exact n10881_0_0j5
  · exact n10881_0_0j6
  · exact n10881_0_0j7
  · exact n10881_0_0j8
  · exact n10881_0_0j9
  · exact n10881_0_0j10
private theorem n10882_0_0j0 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t0
private theorem n10882_0_0j1 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t1
private theorem n10882_0_0j2 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t2
private theorem n10882_0_0j3 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t3
private theorem n10882_0_0j5 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t5
private theorem n10882_0_0j6 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10882_0_0v (fun _ => activeSpan138) n10882_0_0t6
private theorem n10882_0_0j7 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t7
private theorem n10882_0_0j8 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t8
private theorem n10882_0_0j9 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10882_0_0v (by simp) n10882_0_0t9
private theorem n10882_0_0j4 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10882_valid endpointValue10883_valid endpointPass10882_4
private theorem n10882_0_0j10 : SpanFeatureComponent (atomOwner ⟨10882,by decide⟩) 138 (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10882_valid endpointValue10883_valid endpointPass10882_10
theorem atomReplay10882 : Numerics.SpanFeatureBounds (atomOwner ⟨10882,by decide⟩) (atomSpan ⟨10882,by decide⟩) (atomLeft ⟨10882,by decide⟩) (atomRight ⟨10882,by decide⟩) := by
  have hs : atomSpan ⟨10882,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10882,by decide⟩ = (⟨3909539881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10882,by decide⟩ = (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10882_0_0j0
  · exact n10882_0_0j1
  · exact n10882_0_0j2
  · exact n10882_0_0j3
  · exact n10882_0_0j4
  · exact n10882_0_0j5
  · exact n10882_0_0j6
  · exact n10882_0_0j7
  · exact n10882_0_0j8
  · exact n10882_0_0j9
  · exact n10882_0_0j10
private theorem n10883_0_0j0 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t0
private theorem n10883_0_0j1 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t1
private theorem n10883_0_0j2 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t2
private theorem n10883_0_0j3 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t3
private theorem n10883_0_0j5 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t5
private theorem n10883_0_0j6 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10883_0_0v (fun _ => activeSpan138) n10883_0_0t6
private theorem n10883_0_0j7 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t7
private theorem n10883_0_0j8 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t8
private theorem n10883_0_0j9 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10883_0_0v (by simp) n10883_0_0t9
private theorem n10883_0_0j4 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10883_valid endpointValue10884_valid endpointPass10883_4
private theorem n10883_0_0j10 : SpanFeatureComponent (atomOwner ⟨10883,by decide⟩) 138 (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) (⟨282813,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10883_valid endpointValue10884_valid endpointPass10883_10
theorem atomReplay10883 : Numerics.SpanFeatureBounds (atomOwner ⟨10883,by decide⟩) (atomSpan ⟨10883,by decide⟩) (atomLeft ⟨10883,by decide⟩) (atomRight ⟨10883,by decide⟩) := by
  have hs : atomSpan ⟨10883,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10883,by decide⟩ = (⟨31276586449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10883,by decide⟩ = (⟨282813,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10883_0_0j0
  · exact n10883_0_0j1
  · exact n10883_0_0j2
  · exact n10883_0_0j3
  · exact n10883_0_0j4
  · exact n10883_0_0j5
  · exact n10883_0_0j6
  · exact n10883_0_0j7
  · exact n10883_0_0j8
  · exact n10883_0_0j9
  · exact n10883_0_0j10
private theorem n10884_0_0j0 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t0
private theorem n10884_0_0j1 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t1
private theorem n10884_0_0j2 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t2
private theorem n10884_0_0j3 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t3
private theorem n10884_0_0j5 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t5
private theorem n10884_0_0j6 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10884_0_0v (fun _ => activeSpan138) n10884_0_0t6
private theorem n10884_0_0j7 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t7
private theorem n10884_0_0j8 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t8
private theorem n10884_0_0j9 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10884_0_0v (by simp) n10884_0_0t9
private theorem n10884_0_0j4 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10884_valid endpointValue10885_valid endpointPass10884_4
private theorem n10884_0_0j10 : SpanFeatureComponent (atomOwner ⟨10884,by decide⟩) 138 (⟨282813,409600,by decide,by decide⟩ : ℚ) (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10884_valid endpointValue10885_valid endpointPass10884_10
theorem atomReplay10884 : Numerics.SpanFeatureBounds (atomOwner ⟨10884,by decide⟩) (atomSpan ⟨10884,by decide⟩) (atomLeft ⟨10884,by decide⟩) (atomRight ⟨10884,by decide⟩) := by
  have hs : atomSpan ⟨10884,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10884,by decide⟩ = (⟨282813,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10884,by decide⟩ = (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10884_0_0j0
  · exact n10884_0_0j1
  · exact n10884_0_0j2
  · exact n10884_0_0j3
  · exact n10884_0_0j4
  · exact n10884_0_0j5
  · exact n10884_0_0j6
  · exact n10884_0_0j7
  · exact n10884_0_0j8
  · exact n10884_0_0j9
  · exact n10884_0_0j10
private theorem n10885_0_0j0 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t0
private theorem n10885_0_0j1 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t1
private theorem n10885_0_0j2 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t2
private theorem n10885_0_0j3 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t3
private theorem n10885_0_0j5 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t5
private theorem n10885_0_0j6 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10885_0_0v (fun _ => activeSpan138) n10885_0_0t6
private theorem n10885_0_0j7 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t7
private theorem n10885_0_0j8 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t8
private theorem n10885_0_0j9 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10885_0_0v (by simp) n10885_0_0t9
private theorem n10885_0_0j4 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10885_valid endpointValue10886_valid endpointPass10885_4
private theorem n10885_0_0j10 : SpanFeatureComponent (atomOwner ⟨10885,by decide⟩) 138 (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10885_valid endpointValue10886_valid endpointPass10885_10
theorem atomReplay10885 : Numerics.SpanFeatureBounds (atomOwner ⟨10885,by decide⟩) (atomSpan ⟨10885,by decide⟩) (atomLeft ⟨10885,by decide⟩) (atomRight ⟨10885,by decide⟩) := by
  have hs : atomSpan ⟨10885,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10885,by decide⟩ = (⟨31277125583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10885,by decide⟩ = (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10885_0_0j0
  · exact n10885_0_0j1
  · exact n10885_0_0j2
  · exact n10885_0_0j3
  · exact n10885_0_0j4
  · exact n10885_0_0j5
  · exact n10885_0_0j6
  · exact n10885_0_0j7
  · exact n10885_0_0j8
  · exact n10885_0_0j9
  · exact n10885_0_0j10
private theorem n10886_0_0j0 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t0
private theorem n10886_0_0j1 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t1
private theorem n10886_0_0j2 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t2
private theorem n10886_0_0j3 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t3
private theorem n10886_0_0j5 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t5
private theorem n10886_0_0j6 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10886_0_0v (fun _ => activeSpan138) n10886_0_0t6
private theorem n10886_0_0j7 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t7
private theorem n10886_0_0j8 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t8
private theorem n10886_0_0j9 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10886_0_0v (by simp) n10886_0_0t9
private theorem n10886_0_0j4 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10886_valid endpointValue10887_valid endpointPass10886_4
private theorem n10886_0_0j10 : SpanFeatureComponent (atomOwner ⟨10886,by decide⟩) 138 (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10886_valid endpointValue10887_valid endpointPass10886_10
theorem atomReplay10886 : Numerics.SpanFeatureBounds (atomOwner ⟨10886,by decide⟩) (atomSpan ⟨10886,by decide⟩) (atomLeft ⟨10886,by decide⟩) (atomRight ⟨10886,by decide⟩) := by
  have hs : atomSpan ⟨10886,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10886,by decide⟩ = (⟨3909674663,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10886,by decide⟩ = (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10886_0_0j0
  · exact n10886_0_0j1
  · exact n10886_0_0j2
  · exact n10886_0_0j3
  · exact n10886_0_0j4
  · exact n10886_0_0j5
  · exact n10886_0_0j6
  · exact n10886_0_0j7
  · exact n10886_0_0j8
  · exact n10886_0_0j9
  · exact n10886_0_0j10
private theorem n10887_0_0j0 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t0
private theorem n10887_0_0j1 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t1
private theorem n10887_0_0j2 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t2
private theorem n10887_0_0j3 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t3
private theorem n10887_0_0j5 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t5
private theorem n10887_0_0j6 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10887_0_0v (fun _ => activeSpan138) n10887_0_0t6
private theorem n10887_0_0j7 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t7
private theorem n10887_0_0j8 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t8
private theorem n10887_0_0j9 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10887_0_0v (by simp) n10887_0_0t9
private theorem n10887_0_0j4 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10887_valid endpointValue10888_valid endpointPass10887_4
private theorem n10887_0_0j10 : SpanFeatureComponent (atomOwner ⟨10887,by decide⟩) 138 (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) (⟨488717891,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10887_valid endpointValue10888_valid endpointPass10887_10
theorem atomReplay10887 : Numerics.SpanFeatureBounds (atomOwner ⟨10887,by decide⟩) (atomSpan ⟨10887,by decide⟩) (atomLeft ⟨10887,by decide⟩) (atomRight ⟨10887,by decide⟩) := by
  have hs : atomSpan ⟨10887,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10887,by decide⟩ = (⟨1158432239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10887,by decide⟩ = (⟨488717891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10887_0_0j0
  · exact n10887_0_0j1
  · exact n10887_0_0j2
  · exact n10887_0_0j3
  · exact n10887_0_0j4
  · exact n10887_0_0j5
  · exact n10887_0_0j6
  · exact n10887_0_0j7
  · exact n10887_0_0j8
  · exact n10887_0_0j9
  · exact n10887_0_0j10
private theorem n10888_0_0j0 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t0
private theorem n10888_0_0j1 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t1
private theorem n10888_0_0j2 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t2
private theorem n10888_0_0j3 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t3
private theorem n10888_0_0j5 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t5
private theorem n10888_0_0j6 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10888_0_0v (fun _ => activeSpan138) n10888_0_0t6
private theorem n10888_0_0j7 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t7
private theorem n10888_0_0j8 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t8
private theorem n10888_0_0j9 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10888_0_0v (by simp) n10888_0_0t9
private theorem n10888_0_0j4 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10888_valid endpointValue10889_valid endpointPass10888_4
private theorem n10888_0_0j10 : SpanFeatureComponent (atomOwner ⟨10888,by decide⟩) 138 (⟨488717891,707788800,by decide,by decide⟩ : ℚ) (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10888_valid endpointValue10889_valid endpointPass10888_10
theorem atomReplay10888 : Numerics.SpanFeatureBounds (atomOwner ⟨10888,by decide⟩) (atomSpan ⟨10888,by decide⟩) (atomLeft ⟨10888,by decide⟩) (atomRight ⟨10888,by decide⟩) := by
  have hs : atomSpan ⟨10888,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10888,by decide⟩ = (⟨488717891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10888,by decide⟩ = (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10888_0_0j0
  · exact n10888_0_0j1
  · exact n10888_0_0j2
  · exact n10888_0_0j3
  · exact n10888_0_0j4
  · exact n10888_0_0j5
  · exact n10888_0_0j6
  · exact n10888_0_0j7
  · exact n10888_0_0j8
  · exact n10888_0_0j9
  · exact n10888_0_0j10
private theorem n10889_0_0j0 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t0
private theorem n10889_0_0j1 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t1
private theorem n10889_0_0j2 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t2
private theorem n10889_0_0j3 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t3
private theorem n10889_0_0j5 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t5
private theorem n10889_0_0j6 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10889_0_0v (fun _ => activeSpan138) n10889_0_0t6
private theorem n10889_0_0j7 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t7
private theorem n10889_0_0j8 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t8
private theorem n10889_0_0j9 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10889_0_0v (by simp) n10889_0_0t9
private theorem n10889_0_0j4 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10889_valid endpointValue10890_valid endpointPass10889_4
private theorem n10889_0_0j10 : SpanFeatureComponent (atomOwner ⟨10889,by decide⟩) 138 (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) (⟨144807863,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10889_valid endpointValue10890_valid endpointPass10889_10
theorem atomReplay10889 : Numerics.SpanFeatureBounds (atomOwner ⟨10889,by decide⟩) (atomSpan ⟨10889,by decide⟩) (atomLeft ⟨10889,by decide⟩) (atomRight ⟨10889,by decide⟩) := by
  have hs : atomSpan ⟨10889,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10889,by decide⟩ = (⟨31278221011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10889,by decide⟩ = (⟨144807863,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10889_0_0j0
  · exact n10889_0_0j1
  · exact n10889_0_0j2
  · exact n10889_0_0j3
  · exact n10889_0_0j4
  · exact n10889_0_0j5
  · exact n10889_0_0j6
  · exact n10889_0_0j7
  · exact n10889_0_0j8
  · exact n10889_0_0j9
  · exact n10889_0_0j10
private theorem n10890_0_0j0 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t0
private theorem n10890_0_0j1 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t1
private theorem n10890_0_0j2 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t2
private theorem n10890_0_0j3 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t3
private theorem n10890_0_0j5 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t5
private theorem n10890_0_0j6 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10890_0_0v (fun _ => activeSpan138) n10890_0_0t6
private theorem n10890_0_0j7 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t7
private theorem n10890_0_0j8 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t8
private theorem n10890_0_0j9 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10890_0_0v (by simp) n10890_0_0t9
private theorem n10890_0_0j4 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10890_valid endpointValue10891_valid endpointPass10890_4
private theorem n10890_0_0j10 : SpanFeatureComponent (atomOwner ⟨10890,by decide⟩) 138 (⟨144807863,209715200,by decide,by decide⟩ : ℚ) (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10890_valid endpointValue10891_valid endpointPass10890_10
theorem atomReplay10890 : Numerics.SpanFeatureBounds (atomOwner ⟨10890,by decide⟩) (atomSpan ⟨10890,by decide⟩) (atomLeft ⟨10890,by decide⟩) (atomRight ⟨10890,by decide⟩) := by
  have hs : atomSpan ⟨10890,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10890,by decide⟩ = (⟨144807863,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10890,by decide⟩ = (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10890_0_0j0
  · exact n10890_0_0j1
  · exact n10890_0_0j2
  · exact n10890_0_0j3
  · exact n10890_0_0j4
  · exact n10890_0_0j5
  · exact n10890_0_0j6
  · exact n10890_0_0j7
  · exact n10890_0_0j8
  · exact n10890_0_0j9
  · exact n10890_0_0j10
private theorem n10891_0_0j0 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t0
private theorem n10891_0_0j1 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t1
private theorem n10891_0_0j2 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t2
private theorem n10891_0_0j3 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t3
private theorem n10891_0_0j5 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t5
private theorem n10891_0_0j6 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10891_0_0v (fun _ => activeSpan138) n10891_0_0t6
private theorem n10891_0_0j7 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t7
private theorem n10891_0_0j8 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t8
private theorem n10891_0_0j9 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10891_0_0v (by simp) n10891_0_0t9
private theorem n10891_0_0j4 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10891_valid endpointValue10892_valid endpointPass10891_4
private theorem n10891_0_0j10 : SpanFeatureComponent (atomOwner ⟨10891,by decide⟩) 138 (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) (⟨61091909,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10891_valid endpointValue10892_valid endpointPass10891_10
theorem atomReplay10891 : Numerics.SpanFeatureBounds (atomOwner ⟨10891,by decide⟩) (atomSpan ⟨10891,by decide⟩) (atomLeft ⟨10891,by decide⟩) (atomRight ⟨10891,by decide⟩) := by
  have hs : atomSpan ⟨10891,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10891,by decide⟩ = (⟨31278777209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10891,by decide⟩ = (⟨61091909,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10891_0_0j0
  · exact n10891_0_0j1
  · exact n10891_0_0j2
  · exact n10891_0_0j3
  · exact n10891_0_0j4
  · exact n10891_0_0j5
  · exact n10891_0_0j6
  · exact n10891_0_0j7
  · exact n10891_0_0j8
  · exact n10891_0_0j9
  · exact n10891_0_0j10
private theorem n10892_0_0j0 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t0
private theorem n10892_0_0j1 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t1
private theorem n10892_0_0j2 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t2
private theorem n10892_0_0j3 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t3
private theorem n10892_0_0j5 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t5
private theorem n10892_0_0j6 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10892_0_0v (fun _ => activeSpan138) n10892_0_0t6
private theorem n10892_0_0j7 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t7
private theorem n10892_0_0j8 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t8
private theorem n10892_0_0j9 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10892_0_0v (by simp) n10892_0_0t9
private theorem n10892_0_0j4 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10892_valid endpointValue10893_valid endpointPass10892_4
private theorem n10892_0_0j10 : SpanFeatureComponent (atomOwner ⟨10892,by decide⟩) 138 (⟨61091909,88473600,by decide,by decide⟩ : ℚ) (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10892_valid endpointValue10893_valid endpointPass10892_10
theorem atomReplay10892 : Numerics.SpanFeatureBounds (atomOwner ⟨10892,by decide⟩) (atomSpan ⟨10892,by decide⟩) (atomLeft ⟨10892,by decide⟩) (atomRight ⟨10892,by decide⟩) := by
  have hs : atomSpan ⟨10892,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10892,by decide⟩ = (⟨61091909,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10892,by decide⟩ = (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10892_0_0j0
  · exact n10892_0_0j1
  · exact n10892_0_0j2
  · exact n10892_0_0j3
  · exact n10892_0_0j4
  · exact n10892_0_0j5
  · exact n10892_0_0j6
  · exact n10892_0_0j7
  · exact n10892_0_0j8
  · exact n10892_0_0j9
  · exact n10892_0_0j10
private theorem n10893_0_0j0 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t0
private theorem n10893_0_0j1 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t1
private theorem n10893_0_0j2 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t2
private theorem n10893_0_0j3 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t3
private theorem n10893_0_0j5 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t5
private theorem n10893_0_0j6 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10893_0_0v (fun _ => activeSpan138) n10893_0_0t6
private theorem n10893_0_0j7 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t7
private theorem n10893_0_0j8 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t8
private theorem n10893_0_0j9 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10893_0_0v (by simp) n10893_0_0t9
private theorem n10893_0_0j4 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10893_valid endpointValue10894_valid endpointPass10893_4
private theorem n10893_0_0j10 : SpanFeatureComponent (atomOwner ⟨10893,by decide⟩) 138 (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10893_valid endpointValue10894_valid endpointPass10893_10
theorem atomReplay10893 : Numerics.SpanFeatureBounds (atomOwner ⟨10893,by decide⟩) (atomSpan ⟨10893,by decide⟩) (atomLeft ⟨10893,by decide⟩) (atomRight ⟨10893,by decide⟩) := by
  have hs : atomSpan ⟨10893,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10893,by decide⟩ = (⟨1158494037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10893,by decide⟩ = (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10893_0_0j0
  · exact n10893_0_0j1
  · exact n10893_0_0j2
  · exact n10893_0_0j3
  · exact n10893_0_0j4
  · exact n10893_0_0j5
  · exact n10893_0_0j6
  · exact n10893_0_0j7
  · exact n10893_0_0j8
  · exact n10893_0_0j9
  · exact n10893_0_0j10
private theorem n10894_0_0j0 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t0
private theorem n10894_0_0j1 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t1
private theorem n10894_0_0j2 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t2
private theorem n10894_0_0j3 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t3
private theorem n10894_0_0j5 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t5
private theorem n10894_0_0j6 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10894_0_0v (fun _ => activeSpan138) n10894_0_0t6
private theorem n10894_0_0j7 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t7
private theorem n10894_0_0j8 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t8
private theorem n10894_0_0j9 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10894_0_0v (by simp) n10894_0_0t9
private theorem n10894_0_0j4 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10894_valid endpointValue10895_valid endpointPass10894_4
private theorem n10894_0_0j10 : SpanFeatureComponent (atomOwner ⟨10894,by decide⟩) 138 (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10894_valid endpointValue10895_valid endpointPass10894_10
theorem atomReplay10894 : Numerics.SpanFeatureBounds (atomOwner ⟨10894,by decide⟩) (atomSpan ⟨10894,by decide⟩) (atomLeft ⟨10894,by decide⟩) (atomRight ⟨10894,by decide⟩) := by
  have hs : atomSpan ⟨10894,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10894,by decide⟩ = (⟨3909952747,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10894,by decide⟩ = (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10894_0_0j0
  · exact n10894_0_0j1
  · exact n10894_0_0j2
  · exact n10894_0_0j3
  · exact n10894_0_0j4
  · exact n10894_0_0j5
  · exact n10894_0_0j6
  · exact n10894_0_0j7
  · exact n10894_0_0j8
  · exact n10894_0_0j9
  · exact n10894_0_0j10
private theorem n10895_0_0j0 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t0
private theorem n10895_0_0j1 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t1
private theorem n10895_0_0j2 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t2
private theorem n10895_0_0j3 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t3
private theorem n10895_0_0j5 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t5
private theorem n10895_0_0j6 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10895_0_0v (fun _ => activeSpan138) n10895_0_0t6
private theorem n10895_0_0j7 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t7
private theorem n10895_0_0j8 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t8
private theorem n10895_0_0j9 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10895_0_0v (by simp) n10895_0_0t9
private theorem n10895_0_0j4 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10895_valid endpointValue10896_valid endpointPass10895_4
private theorem n10895_0_0j10 : SpanFeatureComponent (atomOwner ⟨10895,by decide⟩) 138 (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) (⟨18101963,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10895_valid endpointValue10896_valid endpointPass10895_10
theorem atomReplay10895 : Numerics.SpanFeatureBounds (atomOwner ⟨10895,by decide⟩) (atomSpan ⟨10895,by decide⟩) (atomLeft ⟨10895,by decide⟩) (atomRight ⟨10895,by decide⟩) := by
  have hs : atomSpan ⟨10895,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10895,by decide⟩ = (⟨31279906333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10895,by decide⟩ = (⟨18101963,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10895_0_0j0
  · exact n10895_0_0j1
  · exact n10895_0_0j2
  · exact n10895_0_0j3
  · exact n10895_0_0j4
  · exact n10895_0_0j5
  · exact n10895_0_0j6
  · exact n10895_0_0j7
  · exact n10895_0_0j8
  · exact n10895_0_0j9
  · exact n10895_0_0j10
private theorem n10896_0_0j0 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t0
private theorem n10896_0_0j1 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t1
private theorem n10896_0_0j2 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t2
private theorem n10896_0_0j3 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t3
private theorem n10896_0_0j5 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t5
private theorem n10896_0_0j6 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10896_0_0v (fun _ => activeSpan138) n10896_0_0t6
private theorem n10896_0_0j7 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t7
private theorem n10896_0_0j8 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t8
private theorem n10896_0_0j9 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10896_0_0v (by simp) n10896_0_0t9
private theorem n10896_0_0j4 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10896_valid endpointValue10897_valid endpointPass10896_4
private theorem n10896_0_0j10 : SpanFeatureComponent (atomOwner ⟨10896,by decide⟩) 138 (⟨18101963,26214400,by decide,by decide⟩ : ℚ) (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10896_valid endpointValue10897_valid endpointPass10896_10
theorem atomReplay10896 : Numerics.SpanFeatureBounds (atomOwner ⟨10896,by decide⟩) (atomSpan ⟨10896,by decide⟩) (atomLeft ⟨10896,by decide⟩) (atomRight ⟨10896,by decide⟩) := by
  have hs : atomSpan ⟨10896,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10896,by decide⟩ = (⟨18101963,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10896,by decide⟩ = (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10896_0_0j0
  · exact n10896_0_0j1
  · exact n10896_0_0j2
  · exact n10896_0_0j3
  · exact n10896_0_0j4
  · exact n10896_0_0j5
  · exact n10896_0_0j6
  · exact n10896_0_0j7
  · exact n10896_0_0j8
  · exact n10896_0_0j9
  · exact n10896_0_0j10
private theorem n10897_0_0j0 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t0
private theorem n10897_0_0j1 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t1
private theorem n10897_0_0j2 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t2
private theorem n10897_0_0j3 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t3
private theorem n10897_0_0j5 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t5
private theorem n10897_0_0j6 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10897_0_0v (fun _ => activeSpan138) n10897_0_0t6
private theorem n10897_0_0j7 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t7
private theorem n10897_0_0j8 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t8
private theorem n10897_0_0j9 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10897_0_0v (by simp) n10897_0_0t9
private theorem n10897_0_0j4 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10897_valid endpointValue10898_valid endpointPass10897_4
private theorem n10897_0_0j10 : SpanFeatureComponent (atomOwner ⟨10897,by decide⟩) 138 (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10897_valid endpointValue10898_valid endpointPass10897_10
theorem atomReplay10897 : Numerics.SpanFeatureBounds (atomOwner ⟨10897,by decide⟩) (atomSpan ⟨10897,by decide⟩) (atomLeft ⟨10897,by decide⟩) (atomRight ⟨10897,by decide⟩) := by
  have hs : atomSpan ⟨10897,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10897,by decide⟩ = (⟨31280479163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10897,by decide⟩ = (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10897_0_0j0
  · exact n10897_0_0j1
  · exact n10897_0_0j2
  · exact n10897_0_0j3
  · exact n10897_0_0j4
  · exact n10897_0_0j5
  · exact n10897_0_0j6
  · exact n10897_0_0j7
  · exact n10897_0_0j8
  · exact n10897_0_0j9
  · exact n10897_0_0j10
private theorem n10898_0_0j0 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t0
private theorem n10898_0_0j1 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t1
private theorem n10898_0_0j2 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t2
private theorem n10898_0_0j3 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t3
private theorem n10898_0_0j5 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t5
private theorem n10898_0_0j6 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10898_0_0v (fun _ => activeSpan138) n10898_0_0t6
private theorem n10898_0_0j7 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t7
private theorem n10898_0_0j8 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t8
private theorem n10898_0_0j9 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10898_0_0v (by simp) n10898_0_0t9
private theorem n10898_0_0j4 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10898_valid endpointValue10899_valid endpointPass10898_4
private theorem n10898_0_0j10 : SpanFeatureComponent (atomOwner ⟨10898,by decide⟩) 138 (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10898_valid endpointValue10899_valid endpointPass10898_10
theorem atomReplay10898 : Numerics.SpanFeatureBounds (atomOwner ⟨10898,by decide⟩) (atomSpan ⟨10898,by decide⟩) (atomLeft ⟨10898,by decide⟩) (atomRight ⟨10898,by decide⟩) := by
  have hs : atomSpan ⟨10898,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10898,by decide⟩ = (⟨3910095953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10898,by decide⟩ = (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10898_0_0j0
  · exact n10898_0_0j1
  · exact n10898_0_0j2
  · exact n10898_0_0j3
  · exact n10898_0_0j4
  · exact n10898_0_0j5
  · exact n10898_0_0j6
  · exact n10898_0_0j7
  · exact n10898_0_0j8
  · exact n10898_0_0j9
  · exact n10898_0_0j10
private theorem n10899_0_0j0 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t0
private theorem n10899_0_0j1 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t1
private theorem n10899_0_0j2 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t2
private theorem n10899_0_0j3 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t3
private theorem n10899_0_0j5 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t5
private theorem n10899_0_0j6 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10899_0_0v (fun _ => activeSpan138) n10899_0_0t6
private theorem n10899_0_0j7 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t7
private theorem n10899_0_0j8 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t8
private theorem n10899_0_0j9 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10899_0_0v (by simp) n10899_0_0t9
private theorem n10899_0_0j4 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10899_valid endpointValue10900_valid endpointPass10899_4
private theorem n10899_0_0j10 : SpanFeatureComponent (atomOwner ⟨10899,by decide⟩) 138 (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) (⟨954631,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10899_valid endpointValue10900_valid endpointPass10899_10
theorem atomReplay10899 : Numerics.SpanFeatureBounds (atomOwner ⟨10899,by decide⟩) (atomSpan ⟨10899,by decide⟩) (atomLeft ⟨10899,by decide⟩) (atomRight ⟨10899,by decide⟩) := by
  have hs : atomSpan ⟨10899,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10899,by decide⟩ = (⟨1158557683,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10899,by decide⟩ = (⟨954631,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10899_0_0j0
  · exact n10899_0_0j1
  · exact n10899_0_0j2
  · exact n10899_0_0j3
  · exact n10899_0_0j4
  · exact n10899_0_0j5
  · exact n10899_0_0j6
  · exact n10899_0_0j7
  · exact n10899_0_0j8
  · exact n10899_0_0j9
  · exact n10899_0_0j10
private theorem n10900_0_0j0 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t0
private theorem n10900_0_0j1 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t1
private theorem n10900_0_0j2 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t2
private theorem n10900_0_0j3 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t3
private theorem n10900_0_0j5 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t5
private theorem n10900_0_0j6 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10900_0_0v (fun _ => activeSpan138) n10900_0_0t6
private theorem n10900_0_0j7 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t7
private theorem n10900_0_0j8 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t8
private theorem n10900_0_0j9 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10900_0_0v (by simp) n10900_0_0t9
private theorem n10900_0_0j4 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10900_valid endpointValue10901_valid endpointPass10900_4
private theorem n10900_0_0j10 : SpanFeatureComponent (atomOwner ⟨10900,by decide⟩) 138 (⟨954631,1382400,by decide,by decide⟩ : ℚ) (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10900_valid endpointValue10901_valid endpointPass10900_10
theorem atomReplay10900 : Numerics.SpanFeatureBounds (atomOwner ⟨10900,by decide⟩) (atomSpan ⟨10900,by decide⟩) (atomLeft ⟨10900,by decide⟩) (atomRight ⟨10900,by decide⟩) := by
  have hs : atomSpan ⟨10900,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10900,by decide⟩ = (⟨954631,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10900,by decide⟩ = (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10900_0_0j0
  · exact n10900_0_0j1
  · exact n10900_0_0j2
  · exact n10900_0_0j3
  · exact n10900_0_0j4
  · exact n10900_0_0j5
  · exact n10900_0_0j6
  · exact n10900_0_0j7
  · exact n10900_0_0j8
  · exact n10900_0_0j9
  · exact n10900_0_0j10
private theorem n10901_0_0j0 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t0
private theorem n10901_0_0j1 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t1
private theorem n10901_0_0j2 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t2
private theorem n10901_0_0j3 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t3
private theorem n10901_0_0j5 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t5
private theorem n10901_0_0j6 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10901_0_0v (fun _ => activeSpan138) n10901_0_0t6
private theorem n10901_0_0j7 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t7
private theorem n10901_0_0j8 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t8
private theorem n10901_0_0j9 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10901_0_0v (by simp) n10901_0_0t9
private theorem n10901_0_0j4 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10901_valid endpointValue10902_valid endpointPass10901_4
private theorem n10901_0_0j10 : SpanFeatureComponent (atomOwner ⟨10901,by decide⟩) 138 (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) (⟨144823773,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10901_valid endpointValue10902_valid endpointPass10901_10
theorem atomReplay10901 : Numerics.SpanFeatureBounds (atomOwner ⟨10901,by decide⟩) (atomSpan ⟨10901,by decide⟩) (atomLeft ⟨10901,by decide⟩) (atomRight ⟨10901,by decide⟩) := by
  have hs : atomSpan ⟨10901,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10901,by decide⟩ = (⟨31281641119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10901,by decide⟩ = (⟨144823773,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10901_0_0j0
  · exact n10901_0_0j1
  · exact n10901_0_0j2
  · exact n10901_0_0j3
  · exact n10901_0_0j4
  · exact n10901_0_0j5
  · exact n10901_0_0j6
  · exact n10901_0_0j7
  · exact n10901_0_0j8
  · exact n10901_0_0j9
  · exact n10901_0_0j10
private theorem n10902_0_0j0 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t0
private theorem n10902_0_0j1 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t1
private theorem n10902_0_0j2 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t2
private theorem n10902_0_0j3 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t3
private theorem n10902_0_0j5 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t5
private theorem n10902_0_0j6 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10902_0_0v (fun _ => activeSpan138) n10902_0_0t6
private theorem n10902_0_0j7 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t7
private theorem n10902_0_0j8 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t8
private theorem n10902_0_0j9 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10902_0_0v (by simp) n10902_0_0t9
private theorem n10902_0_0j4 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10902_valid endpointValue10903_valid endpointPass10902_4
private theorem n10902_0_0j10 : SpanFeatureComponent (atomOwner ⟨10902,by decide⟩) 138 (⟨144823773,209715200,by decide,by decide⟩ : ℚ) (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10902_valid endpointValue10903_valid endpointPass10902_10
theorem atomReplay10902 : Numerics.SpanFeatureBounds (atomOwner ⟨10902,by decide⟩) (atomSpan ⟨10902,by decide⟩) (atomLeft ⟨10902,by decide⟩) (atomRight ⟨10902,by decide⟩) := by
  have hs : atomSpan ⟨10902,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10902,by decide⟩ = (⟨144823773,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10902,by decide⟩ = (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10902_0_0j0
  · exact n10902_0_0j1
  · exact n10902_0_0j2
  · exact n10902_0_0j3
  · exact n10902_0_0j4
  · exact n10902_0_0j5
  · exact n10902_0_0j6
  · exact n10902_0_0j7
  · exact n10902_0_0j8
  · exact n10902_0_0j9
  · exact n10902_0_0j10
private theorem n10903_0_0j0 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t0
private theorem n10903_0_0j1 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t1
private theorem n10903_0_0j2 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t2
private theorem n10903_0_0j3 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t3
private theorem n10903_0_0j5 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t5
private theorem n10903_0_0j6 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10903_0_0v (fun _ => activeSpan138) n10903_0_0t6
private theorem n10903_0_0j7 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t7
private theorem n10903_0_0j8 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t8
private theorem n10903_0_0j9 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10903_0_0v (by simp) n10903_0_0t9
private theorem n10903_0_0j4 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10903_valid endpointValue10904_valid endpointPass10903_4
private theorem n10903_0_0j10 : SpanFeatureComponent (atomOwner ⟨10903,by decide⟩) 138 (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) (⟨488789479,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10903_valid endpointValue10904_valid endpointPass10903_10
theorem atomReplay10903 : Numerics.SpanFeatureBounds (atomOwner ⟨10903,by decide⟩) (atomSpan ⟨10903,by decide⟩) (atomLeft ⟨10903,by decide⟩) (atomRight ⟨10903,by decide⟩) := by
  have hs : atomSpan ⟨10903,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10903,by decide⟩ = (⟨31282230149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10903,by decide⟩ = (⟨488789479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10903_0_0j0
  · exact n10903_0_0j1
  · exact n10903_0_0j2
  · exact n10903_0_0j3
  · exact n10903_0_0j4
  · exact n10903_0_0j5
  · exact n10903_0_0j6
  · exact n10903_0_0j7
  · exact n10903_0_0j8
  · exact n10903_0_0j9
  · exact n10903_0_0j10
private theorem n10904_0_0j0 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t0
private theorem n10904_0_0j1 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t1
private theorem n10904_0_0j2 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t2
private theorem n10904_0_0j3 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t3
private theorem n10904_0_0j5 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t5
private theorem n10904_0_0j6 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10904_0_0v (fun _ => activeSpan138) n10904_0_0t6
private theorem n10904_0_0j7 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t7
private theorem n10904_0_0j8 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t8
private theorem n10904_0_0j9 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10904_0_0v (by simp) n10904_0_0t9
private theorem n10904_0_0j4 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10904_valid endpointValue10905_valid endpointPass10904_4
private theorem n10904_0_0j10 : SpanFeatureComponent (atomOwner ⟨10904,by decide⟩) 138 (⟨488789479,707788800,by decide,by decide⟩ : ℚ) (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10904_valid endpointValue10905_valid endpointPass10904_10
theorem atomReplay10904 : Numerics.SpanFeatureBounds (atomOwner ⟨10904,by decide⟩) (atomSpan ⟨10904,by decide⟩) (atomLeft ⟨10904,by decide⟩) (atomRight ⟨10904,by decide⟩) := by
  have hs : atomSpan ⟨10904,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10904,by decide⟩ = (⟨488789479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10904,by decide⟩ = (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10904_0_0j0
  · exact n10904_0_0j1
  · exact n10904_0_0j2
  · exact n10904_0_0j3
  · exact n10904_0_0j4
  · exact n10904_0_0j5
  · exact n10904_0_0j6
  · exact n10904_0_0j7
  · exact n10904_0_0j8
  · exact n10904_0_0j9
  · exact n10904_0_0j10
private theorem n10905_0_0j0 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t0
private theorem n10905_0_0j1 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t1
private theorem n10905_0_0j2 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t2
private theorem n10905_0_0j3 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t3
private theorem n10905_0_0j5 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t5
private theorem n10905_0_0j6 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10905_0_0v (fun _ => activeSpan138) n10905_0_0t6
private theorem n10905_0_0j7 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t7
private theorem n10905_0_0j8 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t8
private theorem n10905_0_0j9 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10905_0_0v (by simp) n10905_0_0t9
private theorem n10905_0_0j4 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10905_valid endpointValue10906_valid endpointPass10905_4
private theorem n10905_0_0j10 : SpanFeatureComponent (atomOwner ⟨10905,by decide⟩) 138 (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10905_valid endpointValue10906_valid endpointPass10905_10
theorem atomReplay10905 : Numerics.SpanFeatureBounds (atomOwner ⟨10905,by decide⟩) (atomSpan ⟨10905,by decide⟩) (atomLeft ⟨10905,by decide⟩) (atomRight ⟨10905,by decide⟩) := by
  have hs : atomSpan ⟨10905,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10905,by decide⟩ = (⟨1158623129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10905,by decide⟩ = (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10905_0_0j0
  · exact n10905_0_0j1
  · exact n10905_0_0j2
  · exact n10905_0_0j3
  · exact n10905_0_0j4
  · exact n10905_0_0j5
  · exact n10905_0_0j6
  · exact n10905_0_0j7
  · exact n10905_0_0j8
  · exact n10905_0_0j9
  · exact n10905_0_0j10
private theorem n10906_0_0j0 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t0
private theorem n10906_0_0j1 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t1
private theorem n10906_0_0j2 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t2
private theorem n10906_0_0j3 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t3
private theorem n10906_0_0j5 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t5
private theorem n10906_0_0j6 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10906_0_0v (fun _ => activeSpan138) n10906_0_0t6
private theorem n10906_0_0j7 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t7
private theorem n10906_0_0j8 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t8
private theorem n10906_0_0j9 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10906_0_0v (by simp) n10906_0_0t9
private theorem n10906_0_0j4 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10906_valid endpointValue10907_valid endpointPass10906_4
private theorem n10906_0_0j10 : SpanFeatureComponent (atomOwner ⟨10906,by decide⟩) 138 (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10906_valid endpointValue10907_valid endpointPass10906_10
theorem atomReplay10906 : Numerics.SpanFeatureBounds (atomOwner ⟨10906,by decide⟩) (atomSpan ⟨10906,by decide⟩) (atomLeft ⟨10906,by decide⟩) (atomRight ⟨10906,by decide⟩) := by
  have hs : atomSpan ⟨10906,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10906,by decide⟩ = (⟨3910390453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10906,by decide⟩ = (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10906_0_0j0
  · exact n10906_0_0j1
  · exact n10906_0_0j2
  · exact n10906_0_0j3
  · exact n10906_0_0j4
  · exact n10906_0_0j5
  · exact n10906_0_0j6
  · exact n10906_0_0j7
  · exact n10906_0_0j8
  · exact n10906_0_0j9
  · exact n10906_0_0j10
private theorem n10907_0_0j0 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t0
private theorem n10907_0_0j1 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t1
private theorem n10907_0_0j2 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t2
private theorem n10907_0_0j3 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t3
private theorem n10907_0_0j5 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t5
private theorem n10907_0_0j6 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10907_0_0v (fun _ => activeSpan138) n10907_0_0t6
private theorem n10907_0_0j7 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t7
private theorem n10907_0_0j8 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t8
private theorem n10907_0_0j9 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10907_0_0v (by simp) n10907_0_0t9
private theorem n10907_0_0j4 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10907_valid endpointValue10908_valid endpointPass10907_4
private theorem n10907_0_0j10 : SpanFeatureComponent (atomOwner ⟨10907,by decide⟩) 138 (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) (⟨2263001,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10907_valid endpointValue10908_valid endpointPass10907_10
theorem atomReplay10907 : Numerics.SpanFeatureBounds (atomOwner ⟨10907,by decide⟩) (atomSpan ⟨10907,by decide⟩) (atomLeft ⟨10907,by decide⟩) (atomRight ⟨10907,by decide⟩) := by
  have hs : atomSpan ⟨10907,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10907,by decide⟩ = (⟨31283424073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10907,by decide⟩ = (⟨2263001,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10907_0_0j0
  · exact n10907_0_0j1
  · exact n10907_0_0j2
  · exact n10907_0_0j3
  · exact n10907_0_0j4
  · exact n10907_0_0j5
  · exact n10907_0_0j6
  · exact n10907_0_0j7
  · exact n10907_0_0j8
  · exact n10907_0_0j9
  · exact n10907_0_0j10
private theorem n10908_0_0j0 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t0
private theorem n10908_0_0j1 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t1
private theorem n10908_0_0j2 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t2
private theorem n10908_0_0j3 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t3
private theorem n10908_0_0j5 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t5
private theorem n10908_0_0j6 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10908_0_0v (fun _ => activeSpan138) n10908_0_0t6
private theorem n10908_0_0j7 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t7
private theorem n10908_0_0j8 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t8
private theorem n10908_0_0j9 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10908_0_0v (by simp) n10908_0_0t9
private theorem n10908_0_0j4 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10908_valid endpointValue10909_valid endpointPass10908_4
private theorem n10908_0_0j10 : SpanFeatureComponent (atomOwner ⟨10908,by decide⟩) 138 (⟨2263001,3276800,by decide,by decide⟩ : ℚ) (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10908_valid endpointValue10909_valid endpointPass10908_10
theorem atomReplay10908 : Numerics.SpanFeatureBounds (atomOwner ⟨10908,by decide⟩) (atomSpan ⟨10908,by decide⟩) (atomLeft ⟨10908,by decide⟩) (atomRight ⟨10908,by decide⟩) := by
  have hs : atomSpan ⟨10908,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10908,by decide⟩ = (⟨2263001,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10908,by decide⟩ = (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10908_0_0j0
  · exact n10908_0_0j1
  · exact n10908_0_0j2
  · exact n10908_0_0j3
  · exact n10908_0_0j4
  · exact n10908_0_0j5
  · exact n10908_0_0j6
  · exact n10908_0_0j7
  · exact n10908_0_0j8
  · exact n10908_0_0j9
  · exact n10908_0_0j10
private theorem n10909_0_0j0 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t0
private theorem n10909_0_0j1 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t1
private theorem n10909_0_0j2 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t2
private theorem n10909_0_0j3 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t3
private theorem n10909_0_0j4 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t4
private theorem n10909_0_0j5 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t5
private theorem n10909_0_0j6 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10909_0_0v (fun _ => activeSpan138) n10909_0_0t6
private theorem n10909_0_0j7 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t7
private theorem n10909_0_0j8 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t8
private theorem n10909_0_0j9 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t9
private theorem n10909_0_0j10 : SpanFeatureComponent (atomOwner ⟨10909,by decide⟩) 138 (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10909_0_0v (by simp) n10909_0_0t10
theorem atomReplay10909 : Numerics.SpanFeatureBounds (atomOwner ⟨10909,by decide⟩) (atomSpan ⟨10909,by decide⟩) (atomLeft ⟨10909,by decide⟩) (atomRight ⟨10909,by decide⟩) := by
  have hs : atomSpan ⟨10909,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10909,by decide⟩ = (⟨31284028871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10909,by decide⟩ = (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10909_0_0j0
  · exact n10909_0_0j1
  · exact n10909_0_0j2
  · exact n10909_0_0j3
  · exact n10909_0_0j4
  · exact n10909_0_0j5
  · exact n10909_0_0j6
  · exact n10909_0_0j7
  · exact n10909_0_0j8
  · exact n10909_0_0j9
  · exact n10909_0_0j10
private theorem n10910_0_0j0 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t0
private theorem n10910_0_0j1 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t1
private theorem n10910_0_0j2 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t2
private theorem n10910_0_0j3 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t3
private theorem n10910_0_0j5 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t5
private theorem n10910_0_0j6 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10910_0_0v (fun _ => activeSpan138) n10910_0_0t6
private theorem n10910_0_0j7 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t7
private theorem n10910_0_0j8 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t8
private theorem n10910_0_0j9 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10910_0_0v (by simp) n10910_0_0t9
private theorem n10910_0_0j4 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10910_valid endpointValue10911_valid endpointPass10910_4
private theorem n10910_0_0j10 : SpanFeatureComponent (atomOwner ⟨10910,by decide⟩) 138 (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10910_valid endpointValue10911_valid endpointPass10910_10
theorem atomReplay10910 : Numerics.SpanFeatureBounds (atomOwner ⟨10910,by decide⟩) (atomSpan ⟨10910,by decide⟩) (atomLeft ⟨10910,by decide⟩) (atomRight ⟨10910,by decide⟩) := by
  have hs : atomSpan ⟨10910,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10910,by decide⟩ = (⟨3910541651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10910,by decide⟩ = (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10910_0_0j0
  · exact n10910_0_0j1
  · exact n10910_0_0j2
  · exact n10910_0_0j3
  · exact n10910_0_0j4
  · exact n10910_0_0j5
  · exact n10910_0_0j6
  · exact n10910_0_0j7
  · exact n10910_0_0j8
  · exact n10910_0_0j9
  · exact n10910_0_0j10
private theorem n10911_0_0j0 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t0
private theorem n10911_0_0j1 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t1
private theorem n10911_0_0j2 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t2
private theorem n10911_0_0j3 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t3
private theorem n10911_0_0j5 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t5
private theorem n10911_0_0j6 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10911_0_0v (fun _ => activeSpan138) n10911_0_0t6
private theorem n10911_0_0j7 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t7
private theorem n10911_0_0j8 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t8
private theorem n10911_0_0j9 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10911_0_0v (by simp) n10911_0_0t9
private theorem n10911_0_0j4 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10911_valid endpointValue10912_valid endpointPass10911_4
private theorem n10911_0_0j10 : SpanFeatureComponent (atomOwner ⟨10911,by decide⟩) 138 (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) (⟨488827277,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10911_valid endpointValue10912_valid endpointPass10911_10
theorem atomReplay10911 : Numerics.SpanFeatureBounds (atomOwner ⟨10911,by decide⟩) (atomSpan ⟨10911,by decide⟩) (atomLeft ⟨10911,by decide⟩) (atomRight ⟨10911,by decide⟩) := by
  have hs : atomSpan ⟨10911,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10911,by decide⟩ = (⟨1158690327,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10911,by decide⟩ = (⟨488827277,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10911_0_0j0
  · exact n10911_0_0j1
  · exact n10911_0_0j2
  · exact n10911_0_0j3
  · exact n10911_0_0j4
  · exact n10911_0_0j5
  · exact n10911_0_0j6
  · exact n10911_0_0j7
  · exact n10911_0_0j8
  · exact n10911_0_0j9
  · exact n10911_0_0j10

theorem replayPart340 : CoversIndices AtomReplayed 10880 10912 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10880 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10880
  · intro h
    exact atomReplay10881
  · intro h
    exact atomReplay10882
  · intro h
    exact atomReplay10883
  · intro h
    exact atomReplay10884
  · intro h
    exact atomReplay10885
  · intro h
    exact atomReplay10886
  · intro h
    exact atomReplay10887
  · intro h
    exact atomReplay10888
  · intro h
    exact atomReplay10889
  · intro h
    exact atomReplay10890
  · intro h
    exact atomReplay10891
  · intro h
    exact atomReplay10892
  · intro h
    exact atomReplay10893
  · intro h
    exact atomReplay10894
  · intro h
    exact atomReplay10895
  · intro h
    exact atomReplay10896
  · intro h
    exact atomReplay10897
  · intro h
    exact atomReplay10898
  · intro h
    exact atomReplay10899
  · intro h
    exact atomReplay10900
  · intro h
    exact atomReplay10901
  · intro h
    exact atomReplay10902
  · intro h
    exact atomReplay10903
  · intro h
    exact atomReplay10904
  · intro h
    exact atomReplay10905
  · intro h
    exact atomReplay10906
  · intro h
    exact atomReplay10907
  · intro h
    exact atomReplay10908
  · intro h
    exact atomReplay10909
  · intro h
    exact atomReplay10910
  · intro h
    exact atomReplay10911
end Frankl.CertificateFeature
