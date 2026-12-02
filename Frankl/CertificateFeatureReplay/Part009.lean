import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part009
import Frankl.CertificateFeatureReplay.Part007
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n288_0_0j0 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t0
private theorem n288_0_0j1 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t1
private theorem n288_0_0j2 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t2
private theorem n288_0_0j3 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t3
private theorem n288_0_0j5 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t5
private theorem n288_0_0j6 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n288_0_0v (fun _ => activeSpan0) n288_0_0t6
private theorem n288_0_0j7 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t7
private theorem n288_0_0j8 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t8
private theorem n288_0_0j9 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n288_0_0v (by simp) n288_0_0t9
private theorem n288_0_0j4 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue288_valid endpointValue289_valid endpointPass288_4
private theorem n288_0_0j10 : SpanFeatureComponent (atomOwner ⟨288,by decide⟩) 0 (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) (⟨362471,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue288_valid endpointValue289_valid endpointPass288_10
theorem atomReplay288 : Numerics.SpanFeatureBounds (atomOwner ⟨288,by decide⟩) (atomSpan ⟨288,by decide⟩) (atomLeft ⟨288,by decide⟩) (atomRight ⟨288,by decide⟩) := by
  have hs : atomSpan ⟨288,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨288,by decide⟩ = (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨288,by decide⟩ = (⟨362471,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n288_0_0j0
  · exact n288_0_0j1
  · exact n288_0_0j2
  · exact n288_0_0j3
  · exact n288_0_0j4
  · exact n288_0_0j5
  · exact n288_0_0j6
  · exact n288_0_0j7
  · exact n288_0_0j8
  · exact n288_0_0j9
  · exact n288_0_0j10
private theorem n289_0_0j0 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t0
private theorem n289_0_0j1 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t1
private theorem n289_0_0j2 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t2
private theorem n289_0_0j3 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t3
private theorem n289_0_0j5 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t5
private theorem n289_0_0j6 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n289_0_0v (fun _ => activeSpan0) n289_0_0t6
private theorem n289_0_0j7 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t7
private theorem n289_0_0j8 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t8
private theorem n289_0_0j9 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n289_0_0v (by simp) n289_0_0t9
private theorem n289_0_0j4 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue289_valid endpointValue290_valid endpointPass289_4
private theorem n289_0_0j10 : SpanFeatureComponent (atomOwner ⟨289,by decide⟩) 0 (⟨362471,226492416,by decide,by decide⟩ : ℚ) (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue289_valid endpointValue290_valid endpointPass289_10
theorem atomReplay289 : Numerics.SpanFeatureBounds (atomOwner ⟨289,by decide⟩) (atomSpan ⟨289,by decide⟩) (atomLeft ⟨289,by decide⟩) (atomRight ⟨289,by decide⟩) := by
  have hs : atomSpan ⟨289,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨289,by decide⟩ = (⟨362471,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨289,by decide⟩ = (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n289_0_0j0
  · exact n289_0_0j1
  · exact n289_0_0j2
  · exact n289_0_0j3
  · exact n289_0_0j4
  · exact n289_0_0j5
  · exact n289_0_0j6
  · exact n289_0_0j7
  · exact n289_0_0j8
  · exact n289_0_0j9
  · exact n289_0_0j10
private theorem n290_0_0j0 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t0
private theorem n290_0_0j1 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t1
private theorem n290_0_0j2 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t2
private theorem n290_0_0j3 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t3
private theorem n290_0_0j5 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t5
private theorem n290_0_0j6 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n290_0_0v (fun _ => activeSpan0) n290_0_0t6
private theorem n290_0_0j7 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t7
private theorem n290_0_0j8 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t8
private theorem n290_0_0j9 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n290_0_0v (by simp) n290_0_0t9
private theorem n290_0_0j4 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue290_valid endpointValue291_valid endpointPass290_4
private theorem n290_0_0j10 : SpanFeatureComponent (atomOwner ⟨290,by decide⟩) 0 (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) (⟨229147,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue290_valid endpointValue291_valid endpointPass290_10
theorem atomReplay290 : Numerics.SpanFeatureBounds (atomOwner ⟨290,by decide⟩) (atomSpan ⟨290,by decide⟩) (atomLeft ⟨290,by decide⟩) (atomRight ⟨290,by decide⟩) := by
  have hs : atomSpan ⟨290,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨290,by decide⟩ = (⟨2700383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨290,by decide⟩ = (⟨229147,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n290_0_0j0
  · exact n290_0_0j1
  · exact n290_0_0j2
  · exact n290_0_0j3
  · exact n290_0_0j4
  · exact n290_0_0j5
  · exact n290_0_0j6
  · exact n290_0_0j7
  · exact n290_0_0j8
  · exact n290_0_0j9
  · exact n290_0_0j10
private theorem n291_0_0j0 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t0
private theorem n291_0_0j1 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t1
private theorem n291_0_0j2 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t2
private theorem n291_0_0j3 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t3
private theorem n291_0_0j5 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t5
private theorem n291_0_0j6 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n291_0_0v (fun _ => activeSpan0) n291_0_0t6
private theorem n291_0_0j7 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t7
private theorem n291_0_0j8 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t8
private theorem n291_0_0j9 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n291_0_0v (by simp) n291_0_0t9
private theorem n291_0_0j4 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue291_valid endpointValue292_valid endpointPass291_4
private theorem n291_0_0j10 : SpanFeatureComponent (atomOwner ⟨291,by decide⟩) 0 (⟨229147,141557760,by decide,by decide⟩ : ℚ) (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue291_valid endpointValue292_valid endpointPass291_10
theorem atomReplay291 : Numerics.SpanFeatureBounds (atomOwner ⟨291,by decide⟩) (atomSpan ⟨291,by decide⟩) (atomLeft ⟨291,by decide⟩) (atomRight ⟨291,by decide⟩) := by
  have hs : atomSpan ⟨291,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨291,by decide⟩ = (⟨229147,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨291,by decide⟩ = (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n291_0_0j0
  · exact n291_0_0j1
  · exact n291_0_0j2
  · exact n291_0_0j3
  · exact n291_0_0j4
  · exact n291_0_0j5
  · exact n291_0_0j6
  · exact n291_0_0j7
  · exact n291_0_0j8
  · exact n291_0_0j9
  · exact n291_0_0j10
private theorem n292_0_0j0 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t0
private theorem n292_0_0j1 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t1
private theorem n292_0_0j2 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t2
private theorem n292_0_0j3 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t3
private theorem n292_0_0j5 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t5
private theorem n292_0_0j6 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n292_0_0v (fun _ => activeSpan0) n292_0_0t6
private theorem n292_0_0j7 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t7
private theorem n292_0_0j8 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t8
private theorem n292_0_0j9 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n292_0_0v (by simp) n292_0_0t9
private theorem n292_0_0j4 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue292_valid endpointValue293_valid endpointPass292_4
private theorem n292_0_0j10 : SpanFeatureComponent (atomOwner ⟨292,by decide⟩) 0 (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) (⟨343343,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue292_valid endpointValue293_valid endpointPass292_10
theorem atomReplay292 : Numerics.SpanFeatureBounds (atomOwner ⟨292,by decide⟩) (atomSpan ⟨292,by decide⟩) (atomLeft ⟨292,by decide⟩) (atomRight ⟨292,by decide⟩) := by
  have hs : atomSpan ⟨292,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨292,by decide⟩ = (⟨73744291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨292,by decide⟩ = (⟨343343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n292_0_0j0
  · exact n292_0_0j1
  · exact n292_0_0j2
  · exact n292_0_0j3
  · exact n292_0_0j4
  · exact n292_0_0j5
  · exact n292_0_0j6
  · exact n292_0_0j7
  · exact n292_0_0j8
  · exact n292_0_0j9
  · exact n292_0_0j10
private theorem n293_0_0j0 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t0
private theorem n293_0_0j1 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t1
private theorem n293_0_0j2 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t2
private theorem n293_0_0j3 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t3
private theorem n293_0_0j5 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t5
private theorem n293_0_0j6 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n293_0_0v (fun _ => activeSpan0) n293_0_0t6
private theorem n293_0_0j7 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t7
private theorem n293_0_0j8 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t8
private theorem n293_0_0j9 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n293_0_0v (by simp) n293_0_0t9
private theorem n293_0_0j4 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue293_valid endpointValue294_valid endpointPass293_4
private theorem n293_0_0j10 : SpanFeatureComponent (atomOwner ⟨293,by decide⟩) 0 (⟨343343,209715200,by decide,by decide⟩ : ℚ) (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue293_valid endpointValue294_valid endpointPass293_10
theorem atomReplay293 : Numerics.SpanFeatureBounds (atomOwner ⟨293,by decide⟩) (atomSpan ⟨293,by decide⟩) (atomLeft ⟨293,by decide⟩) (atomRight ⟨293,by decide⟩) := by
  have hs : atomSpan ⟨293,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨293,by decide⟩ = (⟨343343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨293,by decide⟩ = (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n293_0_0j0
  · exact n293_0_0j1
  · exact n293_0_0j2
  · exact n293_0_0j3
  · exact n293_0_0j4
  · exact n293_0_0j5
  · exact n293_0_0j6
  · exact n293_0_0j7
  · exact n293_0_0j8
  · exact n293_0_0j9
  · exact n293_0_0j10
private theorem n294_0_0j0 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t0
private theorem n294_0_0j1 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t1
private theorem n294_0_0j2 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t2
private theorem n294_0_0j3 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t3
private theorem n294_0_0j5 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t5
private theorem n294_0_0j6 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n294_0_0v (fun _ => activeSpan0) n294_0_0t6
private theorem n294_0_0j7 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t7
private theorem n294_0_0j8 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t8
private theorem n294_0_0j9 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n294_0_0v (by simp) n294_0_0t9
private theorem n294_0_0j4 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue294_valid endpointValue295_valid endpointPass294_4
private theorem n294_0_0j10 : SpanFeatureComponent (atomOwner ⟨294,by decide⟩) 0 (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) (⟨146483,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue294_valid endpointValue295_valid endpointPass294_10
theorem atomReplay294 : Numerics.SpanFeatureBounds (atomOwner ⟨294,by decide⟩) (atomSpan ⟨294,by decide⟩) (atomLeft ⟨294,by decide⟩) (atomRight ⟨294,by decide⟩) := by
  have hs : atomSpan ⟨294,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨294,by decide⟩ = (⟨2983217,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨294,by decide⟩ = (⟨146483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n294_0_0j0
  · exact n294_0_0j1
  · exact n294_0_0j2
  · exact n294_0_0j3
  · exact n294_0_0j4
  · exact n294_0_0j5
  · exact n294_0_0j6
  · exact n294_0_0j7
  · exact n294_0_0j8
  · exact n294_0_0j9
  · exact n294_0_0j10
private theorem n295_0_0j0 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t0
private theorem n295_0_0j1 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t1
private theorem n295_0_0j2 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t2
private theorem n295_0_0j3 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t3
private theorem n295_0_0j5 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t5
private theorem n295_0_0j6 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n295_0_0v (fun _ => activeSpan0) n295_0_0t6
private theorem n295_0_0j7 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t7
private theorem n295_0_0j8 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t8
private theorem n295_0_0j9 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n295_0_0v (by simp) n295_0_0t9
private theorem n295_0_0j4 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue295_valid endpointValue296_valid endpointPass295_4
private theorem n295_0_0j10 : SpanFeatureComponent (atomOwner ⟨295,by decide⟩) 0 (⟨146483,88473600,by decide,by decide⟩ : ℚ) (⟨558657,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue295_valid endpointValue296_valid endpointPass295_10
theorem atomReplay295 : Numerics.SpanFeatureBounds (atomOwner ⟨295,by decide⟩) (atomSpan ⟨295,by decide⟩) (atomLeft ⟨295,by decide⟩) (atomRight ⟨295,by decide⟩) := by
  have hs : atomSpan ⟨295,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨295,by decide⟩ = (⟨146483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨295,by decide⟩ = (⟨558657,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n295_0_0j0
  · exact n295_0_0j1
  · exact n295_0_0j2
  · exact n295_0_0j3
  · exact n295_0_0j4
  · exact n295_0_0j5
  · exact n295_0_0j6
  · exact n295_0_0j7
  · exact n295_0_0j8
  · exact n295_0_0j9
  · exact n295_0_0j10
private theorem n296_0_0j0 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t0
private theorem n296_0_0j1 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t1
private theorem n296_0_0j2 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t2
private theorem n296_0_0j3 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t3
private theorem n296_0_0j5 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t5
private theorem n296_0_0j6 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n296_0_0v (fun _ => activeSpan0) n296_0_0t6
private theorem n296_0_0j7 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t7
private theorem n296_0_0j8 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t8
private theorem n296_0_0j9 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n296_0_0v (by simp) n296_0_0t9
private theorem n296_0_0j4 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue296_valid endpointValue297_valid endpointPass296_4
private theorem n296_0_0j10 : SpanFeatureComponent (atomOwner ⟨296,by decide⟩) 0 (⟨558657,335544320,by decide,by decide⟩ : ℚ) (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue296_valid endpointValue297_valid endpointPass296_10
theorem atomReplay296 : Numerics.SpanFeatureBounds (atomOwner ⟨296,by decide⟩) (atomSpan ⟨296,by decide⟩) (atomLeft ⟨296,by decide⟩) (atomRight ⟨296,by decide⟩) := by
  have hs : atomSpan ⟨296,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨296,by decide⟩ = (⟨558657,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨296,by decide⟩ = (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n296_0_0j0
  · exact n296_0_0j1
  · exact n296_0_0j2
  · exact n296_0_0j3
  · exact n296_0_0j4
  · exact n296_0_0j5
  · exact n296_0_0j6
  · exact n296_0_0j7
  · exact n296_0_0j8
  · exact n296_0_0j9
  · exact n296_0_0j10
private theorem n297_0_0j0 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t0
private theorem n297_0_0j1 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t1
private theorem n297_0_0j2 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t2
private theorem n297_0_0j3 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t3
private theorem n297_0_0j5 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t5
private theorem n297_0_0j6 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n297_0_0v (fun _ => activeSpan0) n297_0_0t6
private theorem n297_0_0j7 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t7
private theorem n297_0_0j8 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t8
private theorem n297_0_0j9 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n297_0_0v (by simp) n297_0_0t9
private theorem n297_0_0j4 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue297_valid endpointValue298_valid endpointPass297_4
private theorem n297_0_0j10 : SpanFeatureComponent (atomOwner ⟨297,by decide⟩) 0 (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue297_valid endpointValue298_valid endpointPass297_10
theorem atomReplay297 : Numerics.SpanFeatureBounds (atomOwner ⟨297,by decide⟩) (atomSpan ⟨297,by decide⟩) (atomLeft ⟨297,by decide⟩) (atomRight ⟨297,by decide⟩) := by
  have hs : atomSpan ⟨297,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨297,by decide⟩ = (⟨9479827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨297,by decide⟩ = (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n297_0_0j0
  · exact n297_0_0j1
  · exact n297_0_0j2
  · exact n297_0_0j3
  · exact n297_0_0j4
  · exact n297_0_0j5
  · exact n297_0_0j6
  · exact n297_0_0j7
  · exact n297_0_0j8
  · exact n297_0_0j9
  · exact n297_0_0j10
private theorem n298_0_0j0 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t0
private theorem n298_0_0j1 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t1
private theorem n298_0_0j2 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t2
private theorem n298_0_0j3 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t3
private theorem n298_0_0j5 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t5
private theorem n298_0_0j6 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n298_0_0v (fun _ => activeSpan0) n298_0_0t6
private theorem n298_0_0j7 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t7
private theorem n298_0_0j8 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t8
private theorem n298_0_0j9 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n298_0_0v (by simp) n298_0_0t9
private theorem n298_0_0j4 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue298_valid endpointValue299_valid endpointPass298_4
private theorem n298_0_0j10 : SpanFeatureComponent (atomOwner ⟨298,by decide⟩) 0 (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) (⟨1775,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue298_valid endpointValue299_valid endpointPass298_10
theorem atomReplay298 : Numerics.SpanFeatureBounds (atomOwner ⟨298,by decide⟩) (atomSpan ⟨298,by decide⟩) (atomLeft ⟨298,by decide⟩) (atomRight ⟨298,by decide⟩) := by
  have hs : atomSpan ⟨298,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨298,by decide⟩ = (⟨76259053,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨298,by decide⟩ = (⟨1775,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n298_0_0j0
  · exact n298_0_0j1
  · exact n298_0_0j2
  · exact n298_0_0j3
  · exact n298_0_0j4
  · exact n298_0_0j5
  · exact n298_0_0j6
  · exact n298_0_0j7
  · exact n298_0_0j8
  · exact n298_0_0j9
  · exact n298_0_0j10
private theorem n299_0_0j0 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t0
private theorem n299_0_0j1 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t1
private theorem n299_0_0j2 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t2
private theorem n299_0_0j3 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t3
private theorem n299_0_0j5 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t5
private theorem n299_0_0j6 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n299_0_0v (fun _ => activeSpan0) n299_0_0t6
private theorem n299_0_0j7 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t7
private theorem n299_0_0j8 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t8
private theorem n299_0_0j9 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n299_0_0v (by simp) n299_0_0t9
private theorem n299_0_0j4 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue299_valid endpointValue300_valid endpointPass299_4
private theorem n299_0_0j10 : SpanFeatureComponent (atomOwner ⟨299,by decide⟩) 0 (⟨1775,1048576,by decide,by decide⟩ : ℚ) (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue299_valid endpointValue300_valid endpointPass299_10
theorem atomReplay299 : Numerics.SpanFeatureBounds (atomOwner ⟨299,by decide⟩) (atomSpan ⟨299,by decide⟩) (atomLeft ⟨299,by decide⟩) (atomRight ⟨299,by decide⟩) := by
  have hs : atomSpan ⟨299,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨299,by decide⟩ = (⟨1775,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨299,by decide⟩ = (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n299_0_0j0
  · exact n299_0_0j1
  · exact n299_0_0j2
  · exact n299_0_0j3
  · exact n299_0_0j4
  · exact n299_0_0j5
  · exact n299_0_0j6
  · exact n299_0_0j7
  · exact n299_0_0j8
  · exact n299_0_0j9
  · exact n299_0_0j10
private theorem n300_0_0j0 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t0
private theorem n300_0_0j1 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t1
private theorem n300_0_0j2 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t2
private theorem n300_0_0j3 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t3
private theorem n300_0_0j5 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t5
private theorem n300_0_0j6 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n300_0_0v (fun _ => activeSpan0) n300_0_0t6
private theorem n300_0_0j7 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t7
private theorem n300_0_0j8 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t8
private theorem n300_0_0j9 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n300_0_0v (by simp) n300_0_0t9
private theorem n300_0_0j4 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue300_valid endpointValue301_valid endpointPass300_4
private theorem n300_0_0j10 : SpanFeatureComponent (atomOwner ⟨300,by decide⟩) 0 (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) (⟨387617,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue300_valid endpointValue301_valid endpointPass300_10
theorem atomReplay300 : Numerics.SpanFeatureBounds (atomOwner ⟨300,by decide⟩) (atomSpan ⟨300,by decide⟩) (atomLeft ⟨300,by decide⟩) (atomRight ⟨300,by decide⟩) := by
  have hs : atomSpan ⟨300,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨300,by decide⟩ = (⟨77101451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨300,by decide⟩ = (⟨387617,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n300_0_0j0
  · exact n300_0_0j1
  · exact n300_0_0j2
  · exact n300_0_0j3
  · exact n300_0_0j4
  · exact n300_0_0j5
  · exact n300_0_0j6
  · exact n300_0_0j7
  · exact n300_0_0j8
  · exact n300_0_0j9
  · exact n300_0_0j10
private theorem n301_0_0j0 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t0
private theorem n301_0_0j1 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t1
private theorem n301_0_0j2 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t2
private theorem n301_0_0j3 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t3
private theorem n301_0_0j5 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t5
private theorem n301_0_0j6 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n301_0_0v (fun _ => activeSpan0) n301_0_0t6
private theorem n301_0_0j7 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t7
private theorem n301_0_0j8 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t8
private theorem n301_0_0j9 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n301_0_0v (by simp) n301_0_0t9
private theorem n301_0_0j4 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue301_valid endpointValue302_valid endpointPass301_4
private theorem n301_0_0j10 : SpanFeatureComponent (atomOwner ⟨301,by decide⟩) 0 (⟨387617,226492416,by decide,by decide⟩ : ℚ) (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue301_valid endpointValue302_valid endpointPass301_10
theorem atomReplay301 : Numerics.SpanFeatureBounds (atomOwner ⟨301,by decide⟩) (atomSpan ⟨301,by decide⟩) (atomLeft ⟨301,by decide⟩) (atomRight ⟨301,by decide⟩) := by
  have hs : atomSpan ⟨301,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨301,by decide⟩ = (⟨387617,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨301,by decide⟩ = (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n301_0_0j0
  · exact n301_0_0j1
  · exact n301_0_0j2
  · exact n301_0_0j3
  · exact n301_0_0j4
  · exact n301_0_0j5
  · exact n301_0_0j6
  · exact n301_0_0j7
  · exact n301_0_0j8
  · exact n301_0_0j9
  · exact n301_0_0j10
private theorem n302_0_0j0 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t0
private theorem n302_0_0j1 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t1
private theorem n302_0_0j2 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t2
private theorem n302_0_0j3 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t3
private theorem n302_0_0j5 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t5
private theorem n302_0_0j6 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n302_0_0v (fun _ => activeSpan0) n302_0_0t6
private theorem n302_0_0j7 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t7
private theorem n302_0_0j8 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t8
private theorem n302_0_0j9 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n302_0_0v (by simp) n302_0_0t9
private theorem n302_0_0j4 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue302_valid endpointValue303_valid endpointPass302_4
private theorem n302_0_0j10 : SpanFeatureComponent (atomOwner ⟨302,by decide⟩) 0 (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) (⟨19133,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue302_valid endpointValue303_valid endpointPass302_10
theorem atomReplay302 : Numerics.SpanFeatureBounds (atomOwner ⟨302,by decide⟩) (atomSpan ⟨302,by decide⟩) (atomLeft ⟨302,by decide⟩) (atomRight ⟨302,by decide⟩) := by
  have hs : atomSpan ⟨302,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨302,by decide⟩ = (⟨2886883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨302,by decide⟩ = (⟨19133,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n302_0_0j0
  · exact n302_0_0j1
  · exact n302_0_0j2
  · exact n302_0_0j3
  · exact n302_0_0j4
  · exact n302_0_0j5
  · exact n302_0_0j6
  · exact n302_0_0j7
  · exact n302_0_0j8
  · exact n302_0_0j9
  · exact n302_0_0j10
private theorem n303_0_0j0 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t0
private theorem n303_0_0j1 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t1
private theorem n303_0_0j2 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t2
private theorem n303_0_0j3 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t3
private theorem n303_0_0j5 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t5
private theorem n303_0_0j6 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n303_0_0v (fun _ => activeSpan0) n303_0_0t6
private theorem n303_0_0j7 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t7
private theorem n303_0_0j8 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t8
private theorem n303_0_0j9 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n303_0_0v (by simp) n303_0_0t9
private theorem n303_0_0j4 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue303_valid endpointValue304_valid endpointPass303_4
private theorem n303_0_0j10 : SpanFeatureComponent (atomOwner ⟨303,by decide⟩) 0 (⟨19133,11059200,by decide,by decide⟩ : ℚ) (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue303_valid endpointValue304_valid endpointPass303_10
theorem atomReplay303 : Numerics.SpanFeatureBounds (atomOwner ⟨303,by decide⟩) (atomSpan ⟨303,by decide⟩) (atomLeft ⟨303,by decide⟩) (atomRight ⟨303,by decide⟩) := by
  have hs : atomSpan ⟨303,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨303,by decide⟩ = (⟨19133,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨303,by decide⟩ = (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n303_0_0j0
  · exact n303_0_0j1
  · exact n303_0_0j2
  · exact n303_0_0j3
  · exact n303_0_0j4
  · exact n303_0_0j5
  · exact n303_0_0j6
  · exact n303_0_0j7
  · exact n303_0_0j8
  · exact n303_0_0j9
  · exact n303_0_0j10
private theorem n304_0_0j0 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t0
private theorem n304_0_0j1 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t1
private theorem n304_0_0j2 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t2
private theorem n304_0_0j3 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t3
private theorem n304_0_0j5 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t5
private theorem n304_0_0j6 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n304_0_0v (fun _ => activeSpan0) n304_0_0t6
private theorem n304_0_0j7 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t7
private theorem n304_0_0j8 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t8
private theorem n304_0_0j9 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n304_0_0v (by simp) n304_0_0t9
private theorem n304_0_0j4 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue304_valid endpointValue305_valid endpointPass304_4
private theorem n304_0_0j10 : SpanFeatureComponent (atomOwner ⟨304,by decide⟩) 0 (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) (⟨366741,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue304_valid endpointValue305_valid endpointPass304_10
theorem atomReplay304 : Numerics.SpanFeatureBounds (atomOwner ⟨304,by decide⟩) (atomSpan ⟨304,by decide⟩) (atomLeft ⟨304,by decide⟩) (atomRight ⟨304,by decide⟩) := by
  have hs : atomSpan ⟨304,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨304,by decide⟩ = (⟨3151687,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨304,by decide⟩ = (⟨366741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n304_0_0j0
  · exact n304_0_0j1
  · exact n304_0_0j2
  · exact n304_0_0j3
  · exact n304_0_0j4
  · exact n304_0_0j5
  · exact n304_0_0j6
  · exact n304_0_0j7
  · exact n304_0_0j8
  · exact n304_0_0j9
  · exact n304_0_0j10
private theorem n305_0_0j0 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t0
private theorem n305_0_0j1 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t1
private theorem n305_0_0j2 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t2
private theorem n305_0_0j3 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t3
private theorem n305_0_0j5 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t5
private theorem n305_0_0j6 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n305_0_0v (fun _ => activeSpan0) n305_0_0t6
private theorem n305_0_0j7 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t7
private theorem n305_0_0j8 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t8
private theorem n305_0_0j9 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n305_0_0v (by simp) n305_0_0t9
private theorem n305_0_0j4 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue305_valid endpointValue306_valid endpointPass305_4
private theorem n305_0_0j10 : SpanFeatureComponent (atomOwner ⟨305,by decide⟩) 0 (⟨366741,209715200,by decide,by decide⟩ : ℚ) (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue305_valid endpointValue306_valid endpointPass305_10
theorem atomReplay305 : Numerics.SpanFeatureBounds (atomOwner ⟨305,by decide⟩) (atomSpan ⟨305,by decide⟩) (atomLeft ⟨305,by decide⟩) (atomRight ⟨305,by decide⟩) := by
  have hs : atomSpan ⟨305,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨305,by decide⟩ = (⟨366741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨305,by decide⟩ = (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n305_0_0j0
  · exact n305_0_0j1
  · exact n305_0_0j2
  · exact n305_0_0j3
  · exact n305_0_0j4
  · exact n305_0_0j5
  · exact n305_0_0j6
  · exact n305_0_0j7
  · exact n305_0_0j8
  · exact n305_0_0j9
  · exact n305_0_0j10
private theorem n306_0_0j0 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t0
private theorem n306_0_0j1 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t1
private theorem n306_0_0j2 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t2
private theorem n306_0_0j3 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t3
private theorem n306_0_0j5 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t5
private theorem n306_0_0j6 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n306_0_0v (fun _ => activeSpan0) n306_0_0t6
private theorem n306_0_0j7 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t7
private theorem n306_0_0j8 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t8
private theorem n306_0_0j9 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n306_0_0v (by simp) n306_0_0t9
private theorem n306_0_0j4 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue306_valid endpointValue307_valid endpointPass306_4
private theorem n306_0_0j10 : SpanFeatureComponent (atomOwner ⟨306,by decide⟩) 0 (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) (⟨1251019,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue306_valid endpointValue307_valid endpointPass306_10
theorem atomReplay306 : Numerics.SpanFeatureBounds (atomOwner ⟨306,by decide⟩) (atomSpan ⟨306,by decide⟩) (atomLeft ⟨306,by decide⟩) (atomRight ⟨306,by decide⟩) := by
  have hs : atomSpan ⟨306,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨306,by decide⟩ = (⟨15928081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨306,by decide⟩ = (⟨1251019,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n306_0_0j0
  · exact n306_0_0j1
  · exact n306_0_0j2
  · exact n306_0_0j3
  · exact n306_0_0j4
  · exact n306_0_0j5
  · exact n306_0_0j6
  · exact n306_0_0j7
  · exact n306_0_0j8
  · exact n306_0_0j9
  · exact n306_0_0j10
private theorem n307_0_0j0 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t0
private theorem n307_0_0j1 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t1
private theorem n307_0_0j2 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t2
private theorem n307_0_0j3 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t3
private theorem n307_0_0j5 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t5
private theorem n307_0_0j6 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n307_0_0v (fun _ => activeSpan0) n307_0_0t6
private theorem n307_0_0j7 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t7
private theorem n307_0_0j8 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t8
private theorem n307_0_0j9 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n307_0_0v (by simp) n307_0_0t9
private theorem n307_0_0j4 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue307_valid endpointValue308_valid endpointPass307_4
private theorem n307_0_0j10 : SpanFeatureComponent (atomOwner ⟨307,by decide⟩) 0 (⟨1251019,707788800,by decide,by decide⟩ : ℚ) (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue307_valid endpointValue308_valid endpointPass307_10
theorem atomReplay307 : Numerics.SpanFeatureBounds (atomOwner ⟨307,by decide⟩) (atomSpan ⟨307,by decide⟩) (atomLeft ⟨307,by decide⟩) (atomRight ⟨307,by decide⟩) := by
  have hs : atomSpan ⟨307,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨307,by decide⟩ = (⟨1251019,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨307,by decide⟩ = (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n307_0_0j0
  · exact n307_0_0j1
  · exact n307_0_0j2
  · exact n307_0_0j3
  · exact n307_0_0j4
  · exact n307_0_0j5
  · exact n307_0_0j6
  · exact n307_0_0j7
  · exact n307_0_0j8
  · exact n307_0_0j9
  · exact n307_0_0j10
private theorem n308_0_0j0 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t0
private theorem n308_0_0j1 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t1
private theorem n308_0_0j2 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t2
private theorem n308_0_0j3 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t3
private theorem n308_0_0j5 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t5
private theorem n308_0_0j6 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n308_0_0v (fun _ => activeSpan0) n308_0_0t6
private theorem n308_0_0j7 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t7
private theorem n308_0_0j8 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t8
private theorem n308_0_0j9 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n308_0_0v (by simp) n308_0_0t9
private theorem n308_0_0j4 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue308_valid endpointValue309_valid endpointPass308_4
private theorem n308_0_0j10 : SpanFeatureComponent (atomOwner ⟨308,by decide⟩) 0 (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) (⟨404581,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue308_valid endpointValue309_valid endpointPass308_10
theorem atomReplay308 : Numerics.SpanFeatureBounds (atomOwner ⟨308,by decide⟩) (atomSpan ⟨308,by decide⟩) (atomLeft ⟨308,by decide⟩) (atomRight ⟨308,by decide⟩) := by
  have hs : atomSpan ⟨308,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨308,by decide⟩ = (⟨2981129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨308,by decide⟩ = (⟨404581,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n308_0_0j0
  · exact n308_0_0j1
  · exact n308_0_0j2
  · exact n308_0_0j3
  · exact n308_0_0j4
  · exact n308_0_0j5
  · exact n308_0_0j6
  · exact n308_0_0j7
  · exact n308_0_0j8
  · exact n308_0_0j9
  · exact n308_0_0j10
private theorem n309_0_0j0 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t0
private theorem n309_0_0j1 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t1
private theorem n309_0_0j2 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t2
private theorem n309_0_0j3 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t3
private theorem n309_0_0j5 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t5
private theorem n309_0_0j6 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n309_0_0v (fun _ => activeSpan0) n309_0_0t6
private theorem n309_0_0j7 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t7
private theorem n309_0_0j8 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t8
private theorem n309_0_0j9 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n309_0_0v (by simp) n309_0_0t9
private theorem n309_0_0j4 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue309_valid endpointValue310_valid endpointPass309_4
private theorem n309_0_0j10 : SpanFeatureComponent (atomOwner ⟨309,by decide⟩) 0 (⟨404581,226492416,by decide,by decide⟩ : ℚ) (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue309_valid endpointValue310_valid endpointPass309_10
theorem atomReplay309 : Numerics.SpanFeatureBounds (atomOwner ⟨309,by decide⟩) (atomSpan ⟨309,by decide⟩) (atomLeft ⟨309,by decide⟩) (atomRight ⟨309,by decide⟩) := by
  have hs : atomSpan ⟨309,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨309,by decide⟩ = (⟨404581,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨309,by decide⟩ = (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n309_0_0j0
  · exact n309_0_0j1
  · exact n309_0_0j2
  · exact n309_0_0j3
  · exact n309_0_0j4
  · exact n309_0_0j5
  · exact n309_0_0j6
  · exact n309_0_0j7
  · exact n309_0_0j8
  · exact n309_0_0j9
  · exact n309_0_0j10
private theorem n310_0_0j0 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t0
private theorem n310_0_0j1 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t1
private theorem n310_0_0j2 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t2
private theorem n310_0_0j3 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t3
private theorem n310_0_0j5 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t5
private theorem n310_0_0j6 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n310_0_0v (fun _ => activeSpan0) n310_0_0t6
private theorem n310_0_0j7 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t7
private theorem n310_0_0j8 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t8
private theorem n310_0_0j9 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n310_0_0v (by simp) n310_0_0t9
private theorem n310_0_0j4 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue310_valid endpointValue311_valid endpointPass310_4
private theorem n310_0_0j10 : SpanFeatureComponent (atomOwner ⟨310,by decide⟩) 0 (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) (⟨1183,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue310_valid endpointValue311_valid endpointPass310_10
theorem atomReplay310 : Numerics.SpanFeatureBounds (atomOwner ⟨310,by decide⟩) (atomSpan ⟨310,by decide⟩) (atomLeft ⟨310,by decide⟩) (atomRight ⟨310,by decide⟩) := by
  have hs : atomSpan ⟨310,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨310,by decide⟩ = (⟨81342361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨310,by decide⟩ = (⟨1183,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n310_0_0j0
  · exact n310_0_0j1
  · exact n310_0_0j2
  · exact n310_0_0j3
  · exact n310_0_0j4
  · exact n310_0_0j5
  · exact n310_0_0j6
  · exact n310_0_0j7
  · exact n310_0_0j8
  · exact n310_0_0j9
  · exact n310_0_0j10
private theorem n311_0_0j0 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t0
private theorem n311_0_0j1 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t1
private theorem n311_0_0j2 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t2
private theorem n311_0_0j3 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t3
private theorem n311_0_0j5 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t5
private theorem n311_0_0j6 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n311_0_0v (fun _ => activeSpan0) n311_0_0t6
private theorem n311_0_0j7 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t7
private theorem n311_0_0j8 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t8
private theorem n311_0_0j9 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n311_0_0v (by simp) n311_0_0t9
private theorem n311_0_0j4 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue311_valid endpointValue312_valid endpointPass311_4
private theorem n311_0_0j10 : SpanFeatureComponent (atomOwner ⟨311,by decide⟩) 0 (⟨1183,655360,by decide,by decide⟩ : ℚ) (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue311_valid endpointValue312_valid endpointPass311_10
theorem atomReplay311 : Numerics.SpanFeatureBounds (atomOwner ⟨311,by decide⟩) (atomSpan ⟨311,by decide⟩) (atomLeft ⟨311,by decide⟩) (atomRight ⟨311,by decide⟩) := by
  have hs : atomSpan ⟨311,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨311,by decide⟩ = (⟨1183,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨311,by decide⟩ = (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n311_0_0j0
  · exact n311_0_0j1
  · exact n311_0_0j2
  · exact n311_0_0j3
  · exact n311_0_0j4
  · exact n311_0_0j5
  · exact n311_0_0j6
  · exact n311_0_0j7
  · exact n311_0_0j8
  · exact n311_0_0j9
  · exact n311_0_0j10
private theorem n312_0_0j0 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t0
private theorem n312_0_0j1 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t1
private theorem n312_0_0j2 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t2
private theorem n312_0_0j3 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t3
private theorem n312_0_0j5 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t5
private theorem n312_0_0j6 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n312_0_0v (fun _ => activeSpan0) n312_0_0t6
private theorem n312_0_0j7 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t7
private theorem n312_0_0j8 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t8
private theorem n312_0_0j9 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n312_0_0v (by simp) n312_0_0t9
private theorem n312_0_0j4 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue312_valid endpointValue313_valid endpointPass312_4
private theorem n312_0_0j10 : SpanFeatureComponent (atomOwner ⟨312,by decide⟩) 0 (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue312_valid endpointValue313_valid endpointPass312_10
theorem atomReplay312 : Numerics.SpanFeatureBounds (atomOwner ⟨312,by decide⟩) (atomSpan ⟨312,by decide⟩) (atomLeft ⟨312,by decide⟩) (atomRight ⟨312,by decide⟩) := by
  have hs : atomSpan ⟨312,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨312,by decide⟩ = (⟨82195991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨312,by decide⟩ = (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n312_0_0j0
  · exact n312_0_0j1
  · exact n312_0_0j2
  · exact n312_0_0j3
  · exact n312_0_0j4
  · exact n312_0_0j5
  · exact n312_0_0j6
  · exact n312_0_0j7
  · exact n312_0_0j8
  · exact n312_0_0j9
  · exact n312_0_0j10
private theorem n313_0_0j0 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t0
private theorem n313_0_0j1 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t1
private theorem n313_0_0j2 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t2
private theorem n313_0_0j3 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t3
private theorem n313_0_0j5 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t5
private theorem n313_0_0j6 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n313_0_0v (fun _ => activeSpan0) n313_0_0t6
private theorem n313_0_0j7 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t7
private theorem n313_0_0j8 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t8
private theorem n313_0_0j9 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n313_0_0v (by simp) n313_0_0t9
private theorem n313_0_0j4 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue313_valid endpointValue314_valid endpointPass313_4
private theorem n313_0_0j10 : SpanFeatureComponent (atomOwner ⟨313,by decide⟩) 0 (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) (⟨123039,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue313_valid endpointValue314_valid endpointPass313_10
theorem atomReplay313 : Numerics.SpanFeatureBounds (atomOwner ⟨313,by decide⟩) (atomSpan ⟨313,by decide⟩) (atomLeft ⟨313,by decide⟩) (atomRight ⟨313,by decide⟩) := by
  have hs : atomSpan ⟨313,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨313,by decide⟩ = (⟨10327931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨313,by decide⟩ = (⟨123039,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n313_0_0j0
  · exact n313_0_0j1
  · exact n313_0_0j2
  · exact n313_0_0j3
  · exact n313_0_0j4
  · exact n313_0_0j5
  · exact n313_0_0j6
  · exact n313_0_0j7
  · exact n313_0_0j8
  · exact n313_0_0j9
  · exact n313_0_0j10
private theorem n314_0_0j0 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t0
private theorem n314_0_0j1 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t1
private theorem n314_0_0j2 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t2
private theorem n314_0_0j3 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t3
private theorem n314_0_0j5 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t5
private theorem n314_0_0j6 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n314_0_0v (fun _ => activeSpan0) n314_0_0t6
private theorem n314_0_0j7 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t7
private theorem n314_0_0j8 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t8
private theorem n314_0_0j9 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n314_0_0v (by simp) n314_0_0t9
private theorem n314_0_0j4 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue314_valid endpointValue315_valid endpointPass314_4
private theorem n314_0_0j10 : SpanFeatureComponent (atomOwner ⟨314,by decide⟩) 0 (⟨123039,67108864,by decide,by decide⟩ : ℚ) (⟨1304369,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue314_valid endpointValue315_valid endpointPass314_10
theorem atomReplay314 : Numerics.SpanFeatureBounds (atomOwner ⟨314,by decide⟩) (atomSpan ⟨314,by decide⟩) (atomLeft ⟨314,by decide⟩) (atomRight ⟨314,by decide⟩) := by
  have hs : atomSpan ⟨314,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨314,by decide⟩ = (⟨123039,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨314,by decide⟩ = (⟨1304369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n314_0_0j0
  · exact n314_0_0j1
  · exact n314_0_0j2
  · exact n314_0_0j3
  · exact n314_0_0j4
  · exact n314_0_0j5
  · exact n314_0_0j6
  · exact n314_0_0j7
  · exact n314_0_0j8
  · exact n314_0_0j9
  · exact n314_0_0j10
private theorem n315_0_0j0 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t0
private theorem n315_0_0j1 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t1
private theorem n315_0_0j2 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t2
private theorem n315_0_0j3 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t3
private theorem n315_0_0j5 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t5
private theorem n315_0_0j6 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n315_0_0v (fun _ => activeSpan0) n315_0_0t6
private theorem n315_0_0j7 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t7
private theorem n315_0_0j8 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t8
private theorem n315_0_0j9 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n315_0_0v (by simp) n315_0_0t9
private theorem n315_0_0j4 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue315_valid endpointValue316_valid endpointPass315_4
private theorem n315_0_0j10 : SpanFeatureComponent (atomOwner ⟨315,by decide⟩) 0 (⟨1304369,707788800,by decide,by decide⟩ : ℚ) (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue315_valid endpointValue316_valid endpointPass315_10
theorem atomReplay315 : Numerics.SpanFeatureBounds (atomOwner ⟨315,by decide⟩) (atomSpan ⟨315,by decide⟩) (atomLeft ⟨315,by decide⟩) (atomRight ⟨315,by decide⟩) := by
  have hs : atomSpan ⟨315,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨315,by decide⟩ = (⟨1304369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨315,by decide⟩ = (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n315_0_0j0
  · exact n315_0_0j1
  · exact n315_0_0j2
  · exact n315_0_0j3
  · exact n315_0_0j4
  · exact n315_0_0j5
  · exact n315_0_0j6
  · exact n315_0_0j7
  · exact n315_0_0j8
  · exact n315_0_0j9
  · exact n315_0_0j10
private theorem n316_0_0j0 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t0
private theorem n316_0_0j1 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t1
private theorem n316_0_0j2 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t2
private theorem n316_0_0j3 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t3
private theorem n316_0_0j5 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t5
private theorem n316_0_0j6 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n316_0_0v (fun _ => activeSpan0) n316_0_0t6
private theorem n316_0_0j7 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t7
private theorem n316_0_0j8 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t8
private theorem n316_0_0j9 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n316_0_0v (by simp) n316_0_0t9
private theorem n316_0_0j4 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue316_valid endpointValue317_valid endpointPass316_4
private theorem n316_0_0j10 : SpanFeatureComponent (atomOwner ⟨316,by decide⟩) 0 (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) (⟨390451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue316_valid endpointValue317_valid endpointPass316_10
theorem atomReplay316 : Numerics.SpanFeatureBounds (atomOwner ⟨316,by decide⟩) (atomSpan ⟨316,by decide⟩) (atomLeft ⟨316,by decide⟩) (atomRight ⟨316,by decide⟩) := by
  have hs : atomSpan ⟨316,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨316,by decide⟩ = (⟨16781663,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨316,by decide⟩ = (⟨390451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n316_0_0j0
  · exact n316_0_0j1
  · exact n316_0_0j2
  · exact n316_0_0j3
  · exact n316_0_0j4
  · exact n316_0_0j5
  · exact n316_0_0j6
  · exact n316_0_0j7
  · exact n316_0_0j8
  · exact n316_0_0j9
  · exact n316_0_0j10
private theorem n317_0_0j0 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t0
private theorem n317_0_0j1 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t1
private theorem n317_0_0j2 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t2
private theorem n317_0_0j3 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t3
private theorem n317_0_0j5 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t5
private theorem n317_0_0j6 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n317_0_0v (fun _ => activeSpan0) n317_0_0t6
private theorem n317_0_0j7 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t7
private theorem n317_0_0j8 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t8
private theorem n317_0_0j9 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n317_0_0v (by simp) n317_0_0t9
private theorem n317_0_0j4 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue317_valid endpointValue318_valid endpointPass317_4
private theorem n317_0_0j10 : SpanFeatureComponent (atomOwner ⟨317,by decide⟩) 0 (⟨390451,209715200,by decide,by decide⟩ : ℚ) (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue317_valid endpointValue318_valid endpointPass317_10
theorem atomReplay317 : Numerics.SpanFeatureBounds (atomOwner ⟨317,by decide⟩) (atomSpan ⟨317,by decide⟩) (atomLeft ⟨317,by decide⟩) (atomRight ⟨317,by decide⟩) := by
  have hs : atomSpan ⟨317,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨317,by decide⟩ = (⟨390451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨317,by decide⟩ = (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n317_0_0j0
  · exact n317_0_0j1
  · exact n317_0_0j2
  · exact n317_0_0j3
  · exact n317_0_0j4
  · exact n317_0_0j5
  · exact n317_0_0j6
  · exact n317_0_0j7
  · exact n317_0_0j8
  · exact n317_0_0j9
  · exact n317_0_0j10
private theorem n318_0_0j0 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t0
private theorem n318_0_0j1 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t1
private theorem n318_0_0j2 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t2
private theorem n318_0_0j3 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t3
private theorem n318_0_0j5 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t5
private theorem n318_0_0j6 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n318_0_0v (fun _ => activeSpan0) n318_0_0t6
private theorem n318_0_0j7 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t7
private theorem n318_0_0j8 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t8
private theorem n318_0_0j9 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n318_0_0v (by simp) n318_0_0t9
private theorem n318_0_0j4 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue318_valid endpointValue319_valid endpointPass318_4
private theorem n318_0_0j10 : SpanFeatureComponent (atomOwner ⟨318,by decide⟩) 0 (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) (⟨13,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue318_valid endpointValue319_valid endpointPass318_10
theorem atomReplay318 : Numerics.SpanFeatureBounds (atomOwner ⟨318,by decide⟩) (atomSpan ⟨318,by decide⟩) (atomLeft ⟨318,by decide⟩) (atomRight ⟨318,by decide⟩) := by
  have hs : atomSpan ⟨318,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨318,by decide⟩ = (⟨84766913,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨318,by decide⟩ = (⟨13,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n318_0_0j0
  · exact n318_0_0j1
  · exact n318_0_0j2
  · exact n318_0_0j3
  · exact n318_0_0j4
  · exact n318_0_0j5
  · exact n318_0_0j6
  · exact n318_0_0j7
  · exact n318_0_0j8
  · exact n318_0_0j9
  · exact n318_0_0j10
private theorem n319_0_0j0 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t0
private theorem n319_0_0j1 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t1
private theorem n319_0_0j2 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t2
private theorem n319_0_0j3 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t3
private theorem n319_0_0j5 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t5
private theorem n319_0_0j6 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n319_0_0v (fun _ => activeSpan0) n319_0_0t6
private theorem n319_0_0j7 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t7
private theorem n319_0_0j8 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t8
private theorem n319_0_0j9 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n319_0_0v (by simp) n319_0_0t9
private theorem n319_0_0j4 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue319_valid endpointValue320_valid endpointPass319_4
private theorem n319_0_0j10 : SpanFeatureComponent (atomOwner ⟨319,by decide⟩) 0 (⟨13,6912,by decide,by decide⟩ : ℚ) (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue319_valid endpointValue320_valid endpointPass319_10
theorem atomReplay319 : Numerics.SpanFeatureBounds (atomOwner ⟨319,by decide⟩) (atomSpan ⟨319,by decide⟩) (atomLeft ⟨319,by decide⟩) (atomRight ⟨319,by decide⟩) := by
  have hs : atomSpan ⟨319,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨319,by decide⟩ = (⟨13,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨319,by decide⟩ = (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n319_0_0j0
  · exact n319_0_0j1
  · exact n319_0_0j2
  · exact n319_0_0j3
  · exact n319_0_0j4
  · exact n319_0_0j5
  · exact n319_0_0j6
  · exact n319_0_0j7
  · exact n319_0_0j8
  · exact n319_0_0j9
  · exact n319_0_0j10

theorem replayPart9 : CoversIndices AtomReplayed 288 320 := by
  refine coversIndices_of_fin (P := AtomReplayed) 288 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay288
  · intro h
    exact atomReplay289
  · intro h
    exact atomReplay290
  · intro h
    exact atomReplay291
  · intro h
    exact atomReplay292
  · intro h
    exact atomReplay293
  · intro h
    exact atomReplay294
  · intro h
    exact atomReplay295
  · intro h
    exact atomReplay296
  · intro h
    exact atomReplay297
  · intro h
    exact atomReplay298
  · intro h
    exact atomReplay299
  · intro h
    exact atomReplay300
  · intro h
    exact atomReplay301
  · intro h
    exact atomReplay302
  · intro h
    exact atomReplay303
  · intro h
    exact atomReplay304
  · intro h
    exact atomReplay305
  · intro h
    exact atomReplay306
  · intro h
    exact atomReplay307
  · intro h
    exact atomReplay308
  · intro h
    exact atomReplay309
  · intro h
    exact atomReplay310
  · intro h
    exact atomReplay311
  · intro h
    exact atomReplay312
  · intro h
    exact atomReplay313
  · intro h
    exact atomReplay314
  · intro h
    exact atomReplay315
  · intro h
    exact atomReplay316
  · intro h
    exact atomReplay317
  · intro h
    exact atomReplay318
  · intro h
    exact atomReplay319
end Frankl.CertificateFeature
