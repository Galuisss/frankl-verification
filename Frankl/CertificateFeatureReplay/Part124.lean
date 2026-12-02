import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part124
import Frankl.CertificateFeatureReplay.Part122
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3968_0_0j0 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t0
private theorem n3968_0_0j1 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t1
private theorem n3968_0_0j2 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t2
private theorem n3968_0_0j3 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t3
private theorem n3968_0_0j5 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t5
private theorem n3968_0_0j6 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3968_0_0v (fun _ => activeSpan126) n3968_0_0t6
private theorem n3968_0_0j7 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t7
private theorem n3968_0_0j8 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t8
private theorem n3968_0_0j9 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3968_0_0v (by simp) n3968_0_0t9
private theorem n3968_0_0j4 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3968_valid endpointValue3969_valid endpointPass3968_4
private theorem n3968_0_0j10 : SpanFeatureComponent (atomOwner ⟨3968,by decide⟩) 126 (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) (⟨2074853,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3968_valid endpointValue3969_valid endpointPass3968_10
theorem atomReplay3968 : Numerics.SpanFeatureBounds (atomOwner ⟨3968,by decide⟩) (atomSpan ⟨3968,by decide⟩) (atomLeft ⟨3968,by decide⟩) (atomRight ⟨3968,by decide⟩) := by
  have hs : atomSpan ⟨3968,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3968,by decide⟩ = (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3968,by decide⟩ = (⟨2074853,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3968_0_0j0
  · exact n3968_0_0j1
  · exact n3968_0_0j2
  · exact n3968_0_0j3
  · exact n3968_0_0j4
  · exact n3968_0_0j5
  · exact n3968_0_0j6
  · exact n3968_0_0j7
  · exact n3968_0_0j8
  · exact n3968_0_0j9
  · exact n3968_0_0j10
private theorem n3969_0_0j0 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t0
private theorem n3969_0_0j1 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t1
private theorem n3969_0_0j2 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t2
private theorem n3969_0_0j3 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t3
private theorem n3969_0_0j5 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t5
private theorem n3969_0_0j6 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3969_0_0v (fun _ => activeSpan126) n3969_0_0t6
private theorem n3969_0_0j7 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t7
private theorem n3969_0_0j8 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t8
private theorem n3969_0_0j9 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3969_0_0v (by simp) n3969_0_0t9
private theorem n3969_0_0j4 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3969_valid endpointValue3970_valid endpointPass3969_4
private theorem n3969_0_0j10 : SpanFeatureComponent (atomOwner ⟨3969,by decide⟩) 126 (⟨2074853,3276800,by decide,by decide⟩ : ℚ) (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3969_valid endpointValue3970_valid endpointPass3969_10
theorem atomReplay3969 : Numerics.SpanFeatureBounds (atomOwner ⟨3969,by decide⟩) (atomSpan ⟨3969,by decide⟩) (atomLeft ⟨3969,by decide⟩) (atomRight ⟨3969,by decide⟩) := by
  have hs : atomSpan ⟨3969,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3969,by decide⟩ = (⟨2074853,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3969,by decide⟩ = (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3969_0_0j0
  · exact n3969_0_0j1
  · exact n3969_0_0j2
  · exact n3969_0_0j3
  · exact n3969_0_0j4
  · exact n3969_0_0j5
  · exact n3969_0_0j6
  · exact n3969_0_0j7
  · exact n3969_0_0j8
  · exact n3969_0_0j9
  · exact n3969_0_0j10
private theorem n3970_0_0j0 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t0
private theorem n3970_0_0j1 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t1
private theorem n3970_0_0j2 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t2
private theorem n3970_0_0j3 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t3
private theorem n3970_0_0j5 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t5
private theorem n3970_0_0j6 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3970_0_0v (fun _ => activeSpan126) n3970_0_0t6
private theorem n3970_0_0j7 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t7
private theorem n3970_0_0j8 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t8
private theorem n3970_0_0j9 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3970_0_0v (by simp) n3970_0_0t9
private theorem n3970_0_0j4 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3970_valid endpointValue3971_valid endpointPass3970_4
private theorem n3970_0_0j10 : SpanFeatureComponent (atomOwner ⟨3970,by decide⟩) 126 (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3970_valid endpointValue3971_valid endpointPass3970_10
theorem atomReplay3970 : Numerics.SpanFeatureBounds (atomOwner ⟨3970,by decide⟩) (atomSpan ⟨3970,by decide⟩) (atomLeft ⟨3970,by decide⟩) (atomRight ⟨3970,by decide⟩) := by
  have hs : atomSpan ⟨3970,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3970,by decide⟩ = (⟨28683194471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3970,by decide⟩ = (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3970_0_0j0
  · exact n3970_0_0j1
  · exact n3970_0_0j2
  · exact n3970_0_0j3
  · exact n3970_0_0j4
  · exact n3970_0_0j5
  · exact n3970_0_0j6
  · exact n3970_0_0j7
  · exact n3970_0_0j8
  · exact n3970_0_0j9
  · exact n3970_0_0j10
private theorem n3971_0_0j0 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t0
private theorem n3971_0_0j1 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t1
private theorem n3971_0_0j2 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t2
private theorem n3971_0_0j3 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t3
private theorem n3971_0_0j5 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t5
private theorem n3971_0_0j6 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3971_0_0v (fun _ => activeSpan126) n3971_0_0t6
private theorem n3971_0_0j7 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t7
private theorem n3971_0_0j8 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t8
private theorem n3971_0_0j9 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3971_0_0v (by simp) n3971_0_0t9
private theorem n3971_0_0j4 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3971_valid endpointValue3972_valid endpointPass3971_4
private theorem n3971_0_0j10 : SpanFeatureComponent (atomOwner ⟨3971,by decide⟩) 126 (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3971_valid endpointValue3972_valid endpointPass3971_10
theorem atomReplay3971 : Numerics.SpanFeatureBounds (atomOwner ⟨3971,by decide⟩) (atomSpan ⟨3971,by decide⟩) (atomLeft ⟨3971,by decide⟩) (atomRight ⟨3971,by decide⟩) := by
  have hs : atomSpan ⟨3971,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3971,by decide⟩ = (⟨3585452579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3971,by decide⟩ = (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3971_0_0j0
  · exact n3971_0_0j1
  · exact n3971_0_0j2
  · exact n3971_0_0j3
  · exact n3971_0_0j4
  · exact n3971_0_0j5
  · exact n3971_0_0j6
  · exact n3971_0_0j7
  · exact n3971_0_0j8
  · exact n3971_0_0j9
  · exact n3971_0_0j10
private theorem n3972_0_0j0 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t0
private theorem n3972_0_0j1 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t1
private theorem n3972_0_0j2 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t2
private theorem n3972_0_0j3 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t3
private theorem n3972_0_0j5 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t5
private theorem n3972_0_0j6 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3972_0_0v (fun _ => activeSpan126) n3972_0_0t6
private theorem n3972_0_0j7 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t7
private theorem n3972_0_0j8 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t8
private theorem n3972_0_0j9 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3972_0_0v (by simp) n3972_0_0t9
private theorem n3972_0_0j4 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3972_valid endpointValue3973_valid endpointPass3972_4
private theorem n3972_0_0j10 : SpanFeatureComponent (atomOwner ⟨3972,by decide⟩) 126 (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) (⟨448194869,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3972_valid endpointValue3973_valid endpointPass3972_10
theorem atomReplay3972 : Numerics.SpanFeatureBounds (atomOwner ⟨3972,by decide⟩) (atomSpan ⟨3972,by decide⟩) (atomLeft ⟨3972,by decide⟩) (atomRight ⟨3972,by decide⟩) := by
  have hs : atomSpan ⟨3972,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3972,by decide⟩ = (⟨1062372087,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3972,by decide⟩ = (⟨448194869,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3972_0_0j0
  · exact n3972_0_0j1
  · exact n3972_0_0j2
  · exact n3972_0_0j3
  · exact n3972_0_0j4
  · exact n3972_0_0j5
  · exact n3972_0_0j6
  · exact n3972_0_0j7
  · exact n3972_0_0j8
  · exact n3972_0_0j9
  · exact n3972_0_0j10
private theorem n3973_0_0j0 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t0
private theorem n3973_0_0j1 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t1
private theorem n3973_0_0j2 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t2
private theorem n3973_0_0j3 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t3
private theorem n3973_0_0j5 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t5
private theorem n3973_0_0j6 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3973_0_0v (fun _ => activeSpan126) n3973_0_0t6
private theorem n3973_0_0j7 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t7
private theorem n3973_0_0j8 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t8
private theorem n3973_0_0j9 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3973_0_0v (by simp) n3973_0_0t9
private theorem n3973_0_0j4 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3973_valid endpointValue3974_valid endpointPass3973_4
private theorem n3973_0_0j10 : SpanFeatureComponent (atomOwner ⟨3973,by decide⟩) 126 (⟨448194869,707788800,by decide,by decide⟩ : ℚ) (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3973_valid endpointValue3974_valid endpointPass3973_10
theorem atomReplay3973 : Numerics.SpanFeatureBounds (atomOwner ⟨3973,by decide⟩) (atomSpan ⟨3973,by decide⟩) (atomLeft ⟨3973,by decide⟩) (atomRight ⟨3973,by decide⟩) := by
  have hs : atomSpan ⟨3973,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3973,by decide⟩ = (⟨448194869,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3973,by decide⟩ = (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3973_0_0j0
  · exact n3973_0_0j1
  · exact n3973_0_0j2
  · exact n3973_0_0j3
  · exact n3973_0_0j4
  · exact n3973_0_0j5
  · exact n3973_0_0j6
  · exact n3973_0_0j7
  · exact n3973_0_0j8
  · exact n3973_0_0j9
  · exact n3973_0_0j10
private theorem n3974_0_0j0 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t0
private theorem n3974_0_0j1 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t1
private theorem n3974_0_0j2 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t2
private theorem n3974_0_0j3 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t3
private theorem n3974_0_0j5 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t5
private theorem n3974_0_0j6 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3974_0_0v (fun _ => activeSpan126) n3974_0_0t6
private theorem n3974_0_0j7 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t7
private theorem n3974_0_0j8 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t8
private theorem n3974_0_0j9 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3974_0_0v (by simp) n3974_0_0t9
private theorem n3974_0_0j4 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3974_valid endpointValue3975_valid endpointPass3974_4
private theorem n3974_0_0j10 : SpanFeatureComponent (atomOwner ⟨3974,by decide⟩) 126 (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) (⟨132802411,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3974_valid endpointValue3975_valid endpointPass3974_10
theorem atomReplay3974 : Numerics.SpanFeatureBounds (atomOwner ⟨3974,by decide⟩) (atomSpan ⟨3974,by decide⟩) (atomLeft ⟨3974,by decide⟩) (atomRight ⟨3974,by decide⟩) := by
  have hs : atomSpan ⟨3974,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3974,by decide⟩ = (⟨28684896427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3974,by decide⟩ = (⟨132802411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3974_0_0j0
  · exact n3974_0_0j1
  · exact n3974_0_0j2
  · exact n3974_0_0j3
  · exact n3974_0_0j4
  · exact n3974_0_0j5
  · exact n3974_0_0j6
  · exact n3974_0_0j7
  · exact n3974_0_0j8
  · exact n3974_0_0j9
  · exact n3974_0_0j10
private theorem n3975_0_0j0 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t0
private theorem n3975_0_0j1 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t1
private theorem n3975_0_0j2 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t2
private theorem n3975_0_0j3 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t3
private theorem n3975_0_0j5 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t5
private theorem n3975_0_0j6 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3975_0_0v (fun _ => activeSpan126) n3975_0_0t6
private theorem n3975_0_0j7 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t7
private theorem n3975_0_0j8 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t8
private theorem n3975_0_0j9 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3975_0_0v (by simp) n3975_0_0t9
private theorem n3975_0_0j4 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3975_valid endpointValue3976_valid endpointPass3975_4
private theorem n3975_0_0j10 : SpanFeatureComponent (atomOwner ⟨3975,by decide⟩) 126 (⟨132802411,209715200,by decide,by decide⟩ : ℚ) (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3975_valid endpointValue3976_valid endpointPass3975_10
theorem atomReplay3975 : Numerics.SpanFeatureBounds (atomOwner ⟨3975,by decide⟩) (atomSpan ⟨3975,by decide⟩) (atomLeft ⟨3975,by decide⟩) (atomRight ⟨3975,by decide⟩) := by
  have hs : atomSpan ⟨3975,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3975,by decide⟩ = (⟨132802411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3975,by decide⟩ = (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3975_0_0j0
  · exact n3975_0_0j1
  · exact n3975_0_0j2
  · exact n3975_0_0j3
  · exact n3975_0_0j4
  · exact n3975_0_0j5
  · exact n3975_0_0j6
  · exact n3975_0_0j7
  · exact n3975_0_0j8
  · exact n3975_0_0j9
  · exact n3975_0_0j10
private theorem n3976_0_0j0 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t0
private theorem n3976_0_0j1 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t1
private theorem n3976_0_0j2 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t2
private theorem n3976_0_0j3 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t3
private theorem n3976_0_0j5 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t5
private theorem n3976_0_0j6 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3976_0_0v (fun _ => activeSpan126) n3976_0_0t6
private theorem n3976_0_0j7 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t7
private theorem n3976_0_0j8 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t8
private theorem n3976_0_0j9 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3976_0_0v (by simp) n3976_0_0t9
private theorem n3976_0_0j4 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3976_valid endpointValue3977_valid endpointPass3976_4
private theorem n3976_0_0j10 : SpanFeatureComponent (atomOwner ⟨3976,by decide⟩) 126 (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) (⟨7003459,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3976_valid endpointValue3977_valid endpointPass3976_10
theorem atomReplay3976 : Numerics.SpanFeatureBounds (atomOwner ⟨3976,by decide⟩) (atomSpan ⟨3976,by decide⟩) (atomLeft ⟨3976,by decide⟩) (atomRight ⟨3976,by decide⟩) := by
  have hs : atomSpan ⟨3976,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3976,by decide⟩ = (⟨28685744657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3976,by decide⟩ = (⟨7003459,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3976_0_0j0
  · exact n3976_0_0j1
  · exact n3976_0_0j2
  · exact n3976_0_0j3
  · exact n3976_0_0j4
  · exact n3976_0_0j5
  · exact n3976_0_0j6
  · exact n3976_0_0j7
  · exact n3976_0_0j8
  · exact n3976_0_0j9
  · exact n3976_0_0j10
private theorem n3977_0_0j0 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t0
private theorem n3977_0_0j1 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t1
private theorem n3977_0_0j2 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t2
private theorem n3977_0_0j3 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t3
private theorem n3977_0_0j5 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t5
private theorem n3977_0_0j6 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3977_0_0v (fun _ => activeSpan126) n3977_0_0t6
private theorem n3977_0_0j7 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t7
private theorem n3977_0_0j8 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t8
private theorem n3977_0_0j9 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3977_0_0v (by simp) n3977_0_0t9
private theorem n3977_0_0j4 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3977_valid endpointValue3978_valid endpointPass3977_4
private theorem n3977_0_0j10 : SpanFeatureComponent (atomOwner ⟨3977,by decide⟩) 126 (⟨7003459,11059200,by decide,by decide⟩ : ℚ) (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3977_valid endpointValue3978_valid endpointPass3977_10
theorem atomReplay3977 : Numerics.SpanFeatureBounds (atomOwner ⟨3977,by decide⟩) (atomSpan ⟨3977,by decide⟩) (atomLeft ⟨3977,by decide⟩) (atomRight ⟨3977,by decide⟩) := by
  have hs : atomSpan ⟨3977,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3977,by decide⟩ = (⟨7003459,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3977,by decide⟩ = (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3977_0_0j0
  · exact n3977_0_0j1
  · exact n3977_0_0j2
  · exact n3977_0_0j3
  · exact n3977_0_0j4
  · exact n3977_0_0j5
  · exact n3977_0_0j6
  · exact n3977_0_0j7
  · exact n3977_0_0j8
  · exact n3977_0_0j9
  · exact n3977_0_0j10
private theorem n3978_0_0j0 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t0
private theorem n3978_0_0j1 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t1
private theorem n3978_0_0j2 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t2
private theorem n3978_0_0j3 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t3
private theorem n3978_0_0j5 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t5
private theorem n3978_0_0j6 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3978_0_0v (fun _ => activeSpan126) n3978_0_0t6
private theorem n3978_0_0j7 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t7
private theorem n3978_0_0j8 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t8
private theorem n3978_0_0j9 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3978_0_0v (by simp) n3978_0_0t9
private theorem n3978_0_0j4 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3978_valid endpointValue3979_valid endpointPass3978_4
private theorem n3978_0_0j10 : SpanFeatureComponent (atomOwner ⟨3978,by decide⟩) 126 (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3978_valid endpointValue3979_valid endpointPass3978_10
theorem atomReplay3978 : Numerics.SpanFeatureBounds (atomOwner ⟨3978,by decide⟩) (atomSpan ⟨3978,by decide⟩) (atomLeft ⟨3978,by decide⟩) (atomRight ⟨3978,by decide⟩) := by
  have hs : atomSpan ⟨3978,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3978,by decide⟩ = (⟨1062466333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3978,by decide⟩ = (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3978_0_0j0
  · exact n3978_0_0j1
  · exact n3978_0_0j2
  · exact n3978_0_0j3
  · exact n3978_0_0j4
  · exact n3978_0_0j5
  · exact n3978_0_0j6
  · exact n3978_0_0j7
  · exact n3978_0_0j8
  · exact n3978_0_0j9
  · exact n3978_0_0j10
private theorem n3979_0_0j0 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t0
private theorem n3979_0_0j1 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t1
private theorem n3979_0_0j2 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t2
private theorem n3979_0_0j3 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t3
private theorem n3979_0_0j5 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t5
private theorem n3979_0_0j6 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3979_0_0v (fun _ => activeSpan126) n3979_0_0t6
private theorem n3979_0_0j7 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t7
private theorem n3979_0_0j8 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t8
private theorem n3979_0_0j9 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3979_0_0v (by simp) n3979_0_0t9
private theorem n3979_0_0j4 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3979_valid endpointValue3980_valid endpointPass3979_4
private theorem n3979_0_0j10 : SpanFeatureComponent (atomOwner ⟨3979,by decide⟩) 126 (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3979_valid endpointValue3980_valid endpointPass3979_10
theorem atomReplay3979 : Numerics.SpanFeatureBounds (atomOwner ⟨3979,by decide⟩) (atomSpan ⟨3979,by decide⟩) (atomLeft ⟨3979,by decide⟩) (atomRight ⟨3979,by decide⟩) := by
  have hs : atomSpan ⟨3979,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3979,by decide⟩ = (⟨3585876679,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3979,by decide⟩ = (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3979_0_0j0
  · exact n3979_0_0j1
  · exact n3979_0_0j2
  · exact n3979_0_0j3
  · exact n3979_0_0j4
  · exact n3979_0_0j5
  · exact n3979_0_0j6
  · exact n3979_0_0j7
  · exact n3979_0_0j8
  · exact n3979_0_0j9
  · exact n3979_0_0j10
private theorem n3980_0_0j0 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t0
private theorem n3980_0_0j1 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t1
private theorem n3980_0_0j2 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t2
private theorem n3980_0_0j3 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t3
private theorem n3980_0_0j5 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t5
private theorem n3980_0_0j6 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3980_0_0v (fun _ => activeSpan126) n3980_0_0t6
private theorem n3980_0_0j7 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t7
private theorem n3980_0_0j8 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t8
private theorem n3980_0_0j9 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3980_0_0v (by simp) n3980_0_0t9
private theorem n3980_0_0j4 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3980_valid endpointValue3981_valid endpointPass3980_4
private theorem n3980_0_0j10 : SpanFeatureComponent (atomOwner ⟨3980,by decide⟩) 126 (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) (⟨16601769,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3980_valid endpointValue3981_valid endpointPass3980_10
theorem atomReplay3980 : Numerics.SpanFeatureBounds (atomOwner ⟨3980,by decide⟩) (atomSpan ⟨3980,by decide⟩) (atomLeft ⟨3980,by decide⟩) (atomRight ⟨3980,by decide⟩) := by
  have hs : atomSpan ⟨3980,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3980,by decide⟩ = (⟨28687435381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3980,by decide⟩ = (⟨16601769,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3980_0_0j0
  · exact n3980_0_0j1
  · exact n3980_0_0j2
  · exact n3980_0_0j3
  · exact n3980_0_0j4
  · exact n3980_0_0j5
  · exact n3980_0_0j6
  · exact n3980_0_0j7
  · exact n3980_0_0j8
  · exact n3980_0_0j9
  · exact n3980_0_0j10
private theorem n3981_0_0j0 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t0
private theorem n3981_0_0j1 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t1
private theorem n3981_0_0j2 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t2
private theorem n3981_0_0j3 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t3
private theorem n3981_0_0j5 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t5
private theorem n3981_0_0j6 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3981_0_0v (fun _ => activeSpan126) n3981_0_0t6
private theorem n3981_0_0j7 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t7
private theorem n3981_0_0j8 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t8
private theorem n3981_0_0j9 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3981_0_0v (by simp) n3981_0_0t9
private theorem n3981_0_0j4 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3981_valid endpointValue3982_valid endpointPass3981_4
private theorem n3981_0_0j10 : SpanFeatureComponent (atomOwner ⟨3981,by decide⟩) 126 (⟨16601769,26214400,by decide,by decide⟩ : ℚ) (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3981_valid endpointValue3982_valid endpointPass3981_10
theorem atomReplay3981 : Numerics.SpanFeatureBounds (atomOwner ⟨3981,by decide⟩) (atomSpan ⟨3981,by decide⟩) (atomLeft ⟨3981,by decide⟩) (atomRight ⟨3981,by decide⟩) := by
  have hs : atomSpan ⟨3981,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3981,by decide⟩ = (⟨16601769,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3981,by decide⟩ = (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3981_0_0j0
  · exact n3981_0_0j1
  · exact n3981_0_0j2
  · exact n3981_0_0j3
  · exact n3981_0_0j4
  · exact n3981_0_0j5
  · exact n3981_0_0j6
  · exact n3981_0_0j7
  · exact n3981_0_0j8
  · exact n3981_0_0j9
  · exact n3981_0_0j10
private theorem n3982_0_0j0 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t0
private theorem n3982_0_0j1 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t1
private theorem n3982_0_0j2 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t2
private theorem n3982_0_0j3 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t3
private theorem n3982_0_0j5 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t5
private theorem n3982_0_0j6 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3982_0_0v (fun _ => activeSpan126) n3982_0_0t6
private theorem n3982_0_0j7 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t7
private theorem n3982_0_0j8 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t8
private theorem n3982_0_0j9 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3982_0_0v (by simp) n3982_0_0t9
private theorem n3982_0_0j4 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3982_valid endpointValue3983_valid endpointPass3982_4
private theorem n3982_0_0j10 : SpanFeatureComponent (atomOwner ⟨3982,by decide⟩) 126 (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3982_valid endpointValue3983_valid endpointPass3982_10
theorem atomReplay3982 : Numerics.SpanFeatureBounds (atomOwner ⟨3982,by decide⟩) (atomSpan ⟨3982,by decide⟩) (atomLeft ⟨3982,by decide⟩) (atomRight ⟨3982,by decide⟩) := by
  have hs : atomSpan ⟨3982,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3982,by decide⟩ = (⟨28688277779,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3982,by decide⟩ = (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3982_0_0j0
  · exact n3982_0_0j1
  · exact n3982_0_0j2
  · exact n3982_0_0j3
  · exact n3982_0_0j4
  · exact n3982_0_0j5
  · exact n3982_0_0j6
  · exact n3982_0_0j7
  · exact n3982_0_0j8
  · exact n3982_0_0j9
  · exact n3982_0_0j10
private theorem n3983_0_0j0 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t0
private theorem n3983_0_0j1 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t1
private theorem n3983_0_0j2 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t2
private theorem n3983_0_0j3 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t3
private theorem n3983_0_0j5 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t5
private theorem n3983_0_0j6 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3983_0_0v (fun _ => activeSpan126) n3983_0_0t6
private theorem n3983_0_0j7 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t7
private theorem n3983_0_0j8 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t8
private theorem n3983_0_0j9 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3983_0_0v (by simp) n3983_0_0t9
private theorem n3983_0_0j4 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3983_valid endpointValue3984_valid endpointPass3983_4
private theorem n3983_0_0j10 : SpanFeatureComponent (atomOwner ⟨3983,by decide⟩) 126 (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3983_valid endpointValue3984_valid endpointPass3983_10
theorem atomReplay3983 : Numerics.SpanFeatureBounds (atomOwner ⟨3983,by decide⟩) (atomSpan ⟨3983,by decide⟩) (atomLeft ⟨3983,by decide⟩) (atomRight ⟨3983,by decide⟩) := by
  have hs : atomSpan ⟨3983,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3983,by decide⟩ = (⟨3586087277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3983,by decide⟩ = (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3983_0_0j0
  · exact n3983_0_0j1
  · exact n3983_0_0j2
  · exact n3983_0_0j3
  · exact n3983_0_0j4
  · exact n3983_0_0j5
  · exact n3983_0_0j6
  · exact n3983_0_0j7
  · exact n3983_0_0j8
  · exact n3983_0_0j9
  · exact n3983_0_0j10
private theorem n3984_0_0j0 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t0
private theorem n3984_0_0j1 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t1
private theorem n3984_0_0j2 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t2
private theorem n3984_0_0j3 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t3
private theorem n3984_0_0j5 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t5
private theorem n3984_0_0j6 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3984_0_0v (fun _ => activeSpan126) n3984_0_0t6
private theorem n3984_0_0j7 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t7
private theorem n3984_0_0j8 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t8
private theorem n3984_0_0j9 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3984_0_0v (by simp) n3984_0_0t9
private theorem n3984_0_0j4 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3984_valid endpointValue3985_valid endpointPass3984_4
private theorem n3984_0_0j10 : SpanFeatureComponent (atomOwner ⟨3984,by decide⟩) 126 (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) (⟨56034253,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3984_valid endpointValue3985_valid endpointPass3984_10
theorem atomReplay3984 : Numerics.SpanFeatureBounds (atomOwner ⟨3984,by decide⟩) (atomSpan ⟨3984,by decide⟩) (atomLeft ⟨3984,by decide⟩) (atomRight ⟨3984,by decide⟩) := by
  have hs : atomSpan ⟨3984,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3984,by decide⟩ = (⟨1062559931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3984,by decide⟩ = (⟨56034253,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3984_0_0j0
  · exact n3984_0_0j1
  · exact n3984_0_0j2
  · exact n3984_0_0j3
  · exact n3984_0_0j4
  · exact n3984_0_0j5
  · exact n3984_0_0j6
  · exact n3984_0_0j7
  · exact n3984_0_0j8
  · exact n3984_0_0j9
  · exact n3984_0_0j10
private theorem n3985_0_0j0 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t0
private theorem n3985_0_0j1 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t1
private theorem n3985_0_0j2 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t2
private theorem n3985_0_0j3 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t3
private theorem n3985_0_0j5 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t5
private theorem n3985_0_0j6 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3985_0_0v (fun _ => activeSpan126) n3985_0_0t6
private theorem n3985_0_0j7 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t7
private theorem n3985_0_0j8 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t8
private theorem n3985_0_0j9 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3985_0_0v (by simp) n3985_0_0t9
private theorem n3985_0_0j4 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3985_valid endpointValue3986_valid endpointPass3985_4
private theorem n3985_0_0j10 : SpanFeatureComponent (atomOwner ⟨3985,by decide⟩) 126 (⟨56034253,88473600,by decide,by decide⟩ : ℚ) (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3985_valid endpointValue3986_valid endpointPass3985_10
theorem atomReplay3985 : Numerics.SpanFeatureBounds (atomOwner ⟨3985,by decide⟩) (atomSpan ⟨3985,by decide⟩) (atomLeft ⟨3985,by decide⟩) (atomRight ⟨3985,by decide⟩) := by
  have hs : atomSpan ⟨3985,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3985,by decide⟩ = (⟨56034253,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3985,by decide⟩ = (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3985_0_0j0
  · exact n3985_0_0j1
  · exact n3985_0_0j2
  · exact n3985_0_0j3
  · exact n3985_0_0j4
  · exact n3985_0_0j5
  · exact n3985_0_0j6
  · exact n3985_0_0j7
  · exact n3985_0_0j8
  · exact n3985_0_0j9
  · exact n3985_0_0j10
private theorem n3986_0_0j0 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t0
private theorem n3986_0_0j1 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t1
private theorem n3986_0_0j2 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t2
private theorem n3986_0_0j3 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t3
private theorem n3986_0_0j5 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t5
private theorem n3986_0_0j6 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3986_0_0v (fun _ => activeSpan126) n3986_0_0t6
private theorem n3986_0_0j7 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t7
private theorem n3986_0_0j8 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t8
private theorem n3986_0_0j9 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3986_0_0v (by simp) n3986_0_0t9
private theorem n3986_0_0j4 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3986_valid endpointValue3987_valid endpointPass3986_4
private theorem n3986_0_0j10 : SpanFeatureComponent (atomOwner ⟨3986,by decide⟩) 126 (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) (⟨132825809,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3986_valid endpointValue3987_valid endpointPass3986_10
theorem atomReplay3986 : Numerics.SpanFeatureBounds (atomOwner ⟨3986,by decide⟩) (atomSpan ⟨3986,by decide⟩) (atomLeft ⟨3986,by decide⟩) (atomRight ⟨3986,by decide⟩) := by
  have hs : atomSpan ⟨3986,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3986,by decide⟩ = (⟨28689956407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3986,by decide⟩ = (⟨132825809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3986_0_0j0
  · exact n3986_0_0j1
  · exact n3986_0_0j2
  · exact n3986_0_0j3
  · exact n3986_0_0j4
  · exact n3986_0_0j5
  · exact n3986_0_0j6
  · exact n3986_0_0j7
  · exact n3986_0_0j8
  · exact n3986_0_0j9
  · exact n3986_0_0j10
private theorem n3987_0_0j0 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t0
private theorem n3987_0_0j1 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t1
private theorem n3987_0_0j2 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t2
private theorem n3987_0_0j3 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t3
private theorem n3987_0_0j5 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t5
private theorem n3987_0_0j6 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3987_0_0v (fun _ => activeSpan126) n3987_0_0t6
private theorem n3987_0_0j7 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t7
private theorem n3987_0_0j8 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t8
private theorem n3987_0_0j9 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3987_0_0v (by simp) n3987_0_0t9
private theorem n3987_0_0j4 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3987_valid endpointValue3988_valid endpointPass3987_4
private theorem n3987_0_0j10 : SpanFeatureComponent (atomOwner ⟨3987,by decide⟩) 126 (⟨132825809,209715200,by decide,by decide⟩ : ℚ) (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3987_valid endpointValue3988_valid endpointPass3987_10
theorem atomReplay3987 : Numerics.SpanFeatureBounds (atomOwner ⟨3987,by decide⟩) (atomSpan ⟨3987,by decide⟩) (atomLeft ⟨3987,by decide⟩) (atomRight ⟨3987,by decide⟩) := by
  have hs : atomSpan ⟨3987,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3987,by decide⟩ = (⟨132825809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3987,by decide⟩ = (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3987_0_0j0
  · exact n3987_0_0j1
  · exact n3987_0_0j2
  · exact n3987_0_0j3
  · exact n3987_0_0j4
  · exact n3987_0_0j5
  · exact n3987_0_0j6
  · exact n3987_0_0j7
  · exact n3987_0_0j8
  · exact n3987_0_0j9
  · exact n3987_0_0j10
private theorem n3988_0_0j0 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t0
private theorem n3988_0_0j1 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t1
private theorem n3988_0_0j2 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t2
private theorem n3988_0_0j3 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t3
private theorem n3988_0_0j5 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t5
private theorem n3988_0_0j6 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3988_0_0v (fun _ => activeSpan126) n3988_0_0t6
private theorem n3988_0_0j7 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t7
private theorem n3988_0_0j8 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t8
private theorem n3988_0_0j9 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3988_0_0v (by simp) n3988_0_0t9
private theorem n3988_0_0j4 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3988_valid endpointValue3989_valid endpointPass3988_4
private theorem n3988_0_0j10 : SpanFeatureComponent (atomOwner ⟨3988,by decide⟩) 126 (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) (⟨448300153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3988_valid endpointValue3989_valid endpointPass3988_10
theorem atomReplay3988 : Numerics.SpanFeatureBounds (atomOwner ⟨3988,by decide⟩) (atomSpan ⟨3988,by decide⟩) (atomLeft ⟨3988,by decide⟩) (atomRight ⟨3988,by decide⟩) := by
  have hs : atomSpan ⟨3988,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3988,by decide⟩ = (⟨28690792541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3988,by decide⟩ = (⟨448300153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3988_0_0j0
  · exact n3988_0_0j1
  · exact n3988_0_0j2
  · exact n3988_0_0j3
  · exact n3988_0_0j4
  · exact n3988_0_0j5
  · exact n3988_0_0j6
  · exact n3988_0_0j7
  · exact n3988_0_0j8
  · exact n3988_0_0j9
  · exact n3988_0_0j10
private theorem n3989_0_0j0 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t0
private theorem n3989_0_0j1 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t1
private theorem n3989_0_0j2 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t2
private theorem n3989_0_0j3 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t3
private theorem n3989_0_0j5 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t5
private theorem n3989_0_0j6 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3989_0_0v (fun _ => activeSpan126) n3989_0_0t6
private theorem n3989_0_0j7 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t7
private theorem n3989_0_0j8 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t8
private theorem n3989_0_0j9 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3989_0_0v (by simp) n3989_0_0t9
private theorem n3989_0_0j4 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3989_valid endpointValue3990_valid endpointPass3989_4
private theorem n3989_0_0j10 : SpanFeatureComponent (atomOwner ⟨3989,by decide⟩) 126 (⟨448300153,707788800,by decide,by decide⟩ : ℚ) (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3989_valid endpointValue3990_valid endpointPass3989_10
theorem atomReplay3989 : Numerics.SpanFeatureBounds (atomOwner ⟨3989,by decide⟩) (atomSpan ⟨3989,by decide⟩) (atomLeft ⟨3989,by decide⟩) (atomRight ⟨3989,by decide⟩) := by
  have hs : atomSpan ⟨3989,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3989,by decide⟩ = (⟨448300153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3989,by decide⟩ = (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3989_0_0j0
  · exact n3989_0_0j1
  · exact n3989_0_0j2
  · exact n3989_0_0j3
  · exact n3989_0_0j4
  · exact n3989_0_0j5
  · exact n3989_0_0j6
  · exact n3989_0_0j7
  · exact n3989_0_0j8
  · exact n3989_0_0j9
  · exact n3989_0_0j10
private theorem n3990_0_0j0 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t0
private theorem n3990_0_0j1 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t1
private theorem n3990_0_0j2 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t2
private theorem n3990_0_0j3 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t3
private theorem n3990_0_0j5 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t5
private theorem n3990_0_0j6 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3990_0_0v (fun _ => activeSpan126) n3990_0_0t6
private theorem n3990_0_0j7 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t7
private theorem n3990_0_0j8 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t8
private theorem n3990_0_0j9 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3990_0_0v (by simp) n3990_0_0t9
private theorem n3990_0_0j4 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3990_valid endpointValue3991_valid endpointPass3990_4
private theorem n3990_0_0j10 : SpanFeatureComponent (atomOwner ⟨3990,by decide⟩) 126 (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3990_valid endpointValue3991_valid endpointPass3990_10
theorem atomReplay3990 : Numerics.SpanFeatureBounds (atomOwner ⟨3990,by decide⟩) (atomSpan ⟨3990,by decide⟩) (atomLeft ⟨3990,by decide⟩) (atomRight ⟨3990,by decide⟩) := by
  have hs : atomSpan ⟨3990,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3990,by decide⟩ = (⟨1062652833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3990,by decide⟩ = (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3990_0_0j0
  · exact n3990_0_0j1
  · exact n3990_0_0j2
  · exact n3990_0_0j3
  · exact n3990_0_0j4
  · exact n3990_0_0j5
  · exact n3990_0_0j6
  · exact n3990_0_0j7
  · exact n3990_0_0j8
  · exact n3990_0_0j9
  · exact n3990_0_0j10
private theorem n3991_0_0j0 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t0
private theorem n3991_0_0j1 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t1
private theorem n3991_0_0j2 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t2
private theorem n3991_0_0j3 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t3
private theorem n3991_0_0j5 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t5
private theorem n3991_0_0j6 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3991_0_0v (fun _ => activeSpan126) n3991_0_0t6
private theorem n3991_0_0j7 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t7
private theorem n3991_0_0j8 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t8
private theorem n3991_0_0j9 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3991_0_0v (by simp) n3991_0_0t9
private theorem n3991_0_0j4 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3991_valid endpointValue3992_valid endpointPass3991_4
private theorem n3991_0_0j10 : SpanFeatureComponent (atomOwner ⟨3991,by decide⟩) 126 (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3991_valid endpointValue3992_valid endpointPass3991_10
theorem atomReplay3991 : Numerics.SpanFeatureBounds (atomOwner ⟨3991,by decide⟩) (atomSpan ⟨3991,by decide⟩) (atomLeft ⟨3991,by decide⟩) (atomRight ⟨3991,by decide⟩) := by
  have hs : atomSpan ⟨3991,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3991,by decide⟩ = (⟨3586505329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3991,by decide⟩ = (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3991_0_0j0
  · exact n3991_0_0j1
  · exact n3991_0_0j2
  · exact n3991_0_0j3
  · exact n3991_0_0j4
  · exact n3991_0_0j5
  · exact n3991_0_0j6
  · exact n3991_0_0j7
  · exact n3991_0_0j8
  · exact n3991_0_0j9
  · exact n3991_0_0j10
private theorem n3992_0_0j0 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t0
private theorem n3992_0_0j1 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t1
private theorem n3992_0_0j2 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t2
private theorem n3992_0_0j3 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t3
private theorem n3992_0_0j5 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t5
private theorem n3992_0_0j6 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3992_0_0v (fun _ => activeSpan126) n3992_0_0t6
private theorem n3992_0_0j7 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t7
private theorem n3992_0_0j8 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t8
private theorem n3992_0_0j9 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3992_0_0v (by simp) n3992_0_0t9
private theorem n3992_0_0j4 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3992_valid endpointValue3993_valid endpointPass3992_4
private theorem n3992_0_0j10 : SpanFeatureComponent (atomOwner ⟨3992,by decide⟩) 126 (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) (⟨32431,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3992_valid endpointValue3993_valid endpointPass3992_10
theorem atomReplay3992 : Numerics.SpanFeatureBounds (atomOwner ⟨3992,by decide⟩) (atomSpan ⟨3992,by decide⟩) (atomLeft ⟨3992,by decide⟩) (atomRight ⟨3992,by decide⟩) := by
  have hs : atomSpan ⟨3992,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3992,by decide⟩ = (⟨28692458209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3992,by decide⟩ = (⟨32431,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3992_0_0j0
  · exact n3992_0_0j1
  · exact n3992_0_0j2
  · exact n3992_0_0j3
  · exact n3992_0_0j4
  · exact n3992_0_0j5
  · exact n3992_0_0j6
  · exact n3992_0_0j7
  · exact n3992_0_0j8
  · exact n3992_0_0j9
  · exact n3992_0_0j10
private theorem n3993_0_0j0 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t0
private theorem n3993_0_0j1 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t1
private theorem n3993_0_0j2 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t2
private theorem n3993_0_0j3 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t3
private theorem n3993_0_0j5 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t5
private theorem n3993_0_0j6 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3993_0_0v (fun _ => activeSpan126) n3993_0_0t6
private theorem n3993_0_0j7 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t7
private theorem n3993_0_0j8 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t8
private theorem n3993_0_0j9 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3993_0_0v (by simp) n3993_0_0t9
private theorem n3993_0_0j4 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3993_valid endpointValue3994_valid endpointPass3993_4
private theorem n3993_0_0j10 : SpanFeatureComponent (atomOwner ⟨3993,by decide⟩) 126 (⟨32431,51200,by decide,by decide⟩ : ℚ) (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3993_valid endpointValue3994_valid endpointPass3993_10
theorem atomReplay3993 : Numerics.SpanFeatureBounds (atomOwner ⟨3993,by decide⟩) (atomSpan ⟨3993,by decide⟩) (atomLeft ⟨3993,by decide⟩) (atomRight ⟨3993,by decide⟩) := by
  have hs : atomSpan ⟨3993,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3993,by decide⟩ = (⟨32431,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3993,by decide⟩ = (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3993_0_0j0
  · exact n3993_0_0j1
  · exact n3993_0_0j2
  · exact n3993_0_0j3
  · exact n3993_0_0j4
  · exact n3993_0_0j5
  · exact n3993_0_0j6
  · exact n3993_0_0j7
  · exact n3993_0_0j8
  · exact n3993_0_0j9
  · exact n3993_0_0j10
private theorem n3994_0_0j0 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t0
private theorem n3994_0_0j1 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t1
private theorem n3994_0_0j2 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t2
private theorem n3994_0_0j3 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t3
private theorem n3994_0_0j5 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t5
private theorem n3994_0_0j6 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3994_0_0v (fun _ => activeSpan126) n3994_0_0t6
private theorem n3994_0_0j7 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t7
private theorem n3994_0_0j8 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t8
private theorem n3994_0_0j9 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3994_0_0v (by simp) n3994_0_0t9
private theorem n3994_0_0j4 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3994_valid endpointValue3995_valid endpointPass3994_4
private theorem n3994_0_0j10 : SpanFeatureComponent (atomOwner ⟨3994,by decide⟩) 126 (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3994_valid endpointValue3995_valid endpointPass3994_10
theorem atomReplay3994 : Numerics.SpanFeatureBounds (atomOwner ⟨3994,by decide⟩) (atomSpan ⟨3994,by decide⟩) (atomLeft ⟨3994,by decide⟩) (atomRight ⟨3994,by decide⟩) := by
  have hs : atomSpan ⟨3994,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3994,by decide⟩ = (⟨28693287647,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3994,by decide⟩ = (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3994_0_0j0
  · exact n3994_0_0j1
  · exact n3994_0_0j2
  · exact n3994_0_0j3
  · exact n3994_0_0j4
  · exact n3994_0_0j5
  · exact n3994_0_0j6
  · exact n3994_0_0j7
  · exact n3994_0_0j8
  · exact n3994_0_0j9
  · exact n3994_0_0j10
private theorem n3995_0_0j0 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t0
private theorem n3995_0_0j1 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t1
private theorem n3995_0_0j2 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t2
private theorem n3995_0_0j3 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t3
private theorem n3995_0_0j5 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t5
private theorem n3995_0_0j6 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3995_0_0v (fun _ => activeSpan126) n3995_0_0t6
private theorem n3995_0_0j7 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t7
private theorem n3995_0_0j8 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t8
private theorem n3995_0_0j9 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3995_0_0v (by simp) n3995_0_0t9
private theorem n3995_0_0j4 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3995_valid endpointValue3996_valid endpointPass3995_4
private theorem n3995_0_0j10 : SpanFeatureComponent (atomOwner ⟨3995,by decide⟩) 126 (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3995_valid endpointValue3996_valid endpointPass3995_10
theorem atomReplay3995 : Numerics.SpanFeatureBounds (atomOwner ⟨3995,by decide⟩) (atomSpan ⟨3995,by decide⟩) (atomLeft ⟨3995,by decide⟩) (atomRight ⟨3995,by decide⟩) := by
  have hs : atomSpan ⟨3995,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3995,by decide⟩ = (⟨3586712687,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3995,by decide⟩ = (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3995_0_0j0
  · exact n3995_0_0j1
  · exact n3995_0_0j2
  · exact n3995_0_0j3
  · exact n3995_0_0j4
  · exact n3995_0_0j5
  · exact n3995_0_0j6
  · exact n3995_0_0j7
  · exact n3995_0_0j8
  · exact n3995_0_0j9
  · exact n3995_0_0j10
private theorem n3996_0_0j0 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t0
private theorem n3996_0_0j1 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t1
private theorem n3996_0_0j2 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t2
private theorem n3996_0_0j3 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t3
private theorem n3996_0_0j5 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t5
private theorem n3996_0_0j6 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3996_0_0v (fun _ => activeSpan126) n3996_0_0t6
private theorem n3996_0_0j7 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t7
private theorem n3996_0_0j8 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t8
private theorem n3996_0_0j9 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3996_0_0v (by simp) n3996_0_0t9
private theorem n3996_0_0j4 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3996_valid endpointValue3997_valid endpointPass3996_4
private theorem n3996_0_0j10 : SpanFeatureComponent (atomOwner ⟨3996,by decide⟩) 126 (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) (⟨448351991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3996_valid endpointValue3997_valid endpointPass3996_10
theorem atomReplay3996 : Numerics.SpanFeatureBounds (atomOwner ⟨3996,by decide⟩) (atomSpan ⟨3996,by decide⟩) (atomLeft ⟨3996,by decide⟩) (atomRight ⟨3996,by decide⟩) := by
  have hs : atomSpan ⟨3996,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3996,by decide⟩ = (⟨1062744991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3996,by decide⟩ = (⟨448351991,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3996_0_0j0
  · exact n3996_0_0j1
  · exact n3996_0_0j2
  · exact n3996_0_0j3
  · exact n3996_0_0j4
  · exact n3996_0_0j5
  · exact n3996_0_0j6
  · exact n3996_0_0j7
  · exact n3996_0_0j8
  · exact n3996_0_0j9
  · exact n3996_0_0j10
private theorem n3997_0_0j0 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t0
private theorem n3997_0_0j1 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t1
private theorem n3997_0_0j2 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t2
private theorem n3997_0_0j3 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t3
private theorem n3997_0_0j5 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t5
private theorem n3997_0_0j6 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3997_0_0v (fun _ => activeSpan126) n3997_0_0t6
private theorem n3997_0_0j7 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t7
private theorem n3997_0_0j8 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t8
private theorem n3997_0_0j9 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3997_0_0v (by simp) n3997_0_0t9
private theorem n3997_0_0j4 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3997_valid endpointValue3998_valid endpointPass3997_4
private theorem n3997_0_0j10 : SpanFeatureComponent (atomOwner ⟨3997,by decide⟩) 126 (⟨448351991,707788800,by decide,by decide⟩ : ℚ) (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3997_valid endpointValue3998_valid endpointPass3997_10
theorem atomReplay3997 : Numerics.SpanFeatureBounds (atomOwner ⟨3997,by decide⟩) (atomSpan ⟨3997,by decide⟩) (atomLeft ⟨3997,by decide⟩) (atomRight ⟨3997,by decide⟩) := by
  have hs : atomSpan ⟨3997,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3997,by decide⟩ = (⟨448351991,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3997,by decide⟩ = (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3997_0_0j0
  · exact n3997_0_0j1
  · exact n3997_0_0j2
  · exact n3997_0_0j3
  · exact n3997_0_0j4
  · exact n3997_0_0j5
  · exact n3997_0_0j6
  · exact n3997_0_0j7
  · exact n3997_0_0j8
  · exact n3997_0_0j9
  · exact n3997_0_0j10
private theorem n3998_0_0j0 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t0
private theorem n3998_0_0j1 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t1
private theorem n3998_0_0j2 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t2
private theorem n3998_0_0j3 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t3
private theorem n3998_0_0j5 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t5
private theorem n3998_0_0j6 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3998_0_0v (fun _ => activeSpan126) n3998_0_0t6
private theorem n3998_0_0j7 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t7
private theorem n3998_0_0j8 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t8
private theorem n3998_0_0j9 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3998_0_0v (by simp) n3998_0_0t9
private theorem n3998_0_0j4 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3998_valid endpointValue3999_valid endpointPass3998_4
private theorem n3998_0_0j10 : SpanFeatureComponent (atomOwner ⟨3998,by decide⟩) 126 (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) (⟨132848847,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3998_valid endpointValue3999_valid endpointPass3998_10
theorem atomReplay3998 : Numerics.SpanFeatureBounds (atomOwner ⟨3998,by decide⟩) (atomSpan ⟨3998,by decide⟩) (atomLeft ⟨3998,by decide⟩) (atomRight ⟨3998,by decide⟩) := by
  have hs : atomSpan ⟨3998,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3998,by decide⟩ = (⟨28694939491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3998,by decide⟩ = (⟨132848847,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3998_0_0j0
  · exact n3998_0_0j1
  · exact n3998_0_0j2
  · exact n3998_0_0j3
  · exact n3998_0_0j4
  · exact n3998_0_0j5
  · exact n3998_0_0j6
  · exact n3998_0_0j7
  · exact n3998_0_0j8
  · exact n3998_0_0j9
  · exact n3998_0_0j10
private theorem n3999_0_0j0 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t0
private theorem n3999_0_0j1 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t1
private theorem n3999_0_0j2 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t2
private theorem n3999_0_0j3 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t3
private theorem n3999_0_0j5 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t5
private theorem n3999_0_0j6 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3999_0_0v (fun _ => activeSpan126) n3999_0_0t6
private theorem n3999_0_0j7 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t7
private theorem n3999_0_0j8 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t8
private theorem n3999_0_0j9 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3999_0_0v (by simp) n3999_0_0t9
private theorem n3999_0_0j4 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3999_valid endpointValue4000_valid endpointPass3999_4
private theorem n3999_0_0j10 : SpanFeatureComponent (atomOwner ⟨3999,by decide⟩) 126 (⟨132848847,209715200,by decide,by decide⟩ : ℚ) (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3999_valid endpointValue4000_valid endpointPass3999_10
theorem atomReplay3999 : Numerics.SpanFeatureBounds (atomOwner ⟨3999,by decide⟩) (atomSpan ⟨3999,by decide⟩) (atomLeft ⟨3999,by decide⟩) (atomRight ⟨3999,by decide⟩) := by
  have hs : atomSpan ⟨3999,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3999,by decide⟩ = (⟨132848847,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3999,by decide⟩ = (⟨28695761801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3999_0_0j0
  · exact n3999_0_0j1
  · exact n3999_0_0j2
  · exact n3999_0_0j3
  · exact n3999_0_0j4
  · exact n3999_0_0j5
  · exact n3999_0_0j6
  · exact n3999_0_0j7
  · exact n3999_0_0j8
  · exact n3999_0_0j9
  · exact n3999_0_0j10

theorem replayPart124 : CoversIndices AtomReplayed 3968 4000 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3968 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3968
  · intro h
    exact atomReplay3969
  · intro h
    exact atomReplay3970
  · intro h
    exact atomReplay3971
  · intro h
    exact atomReplay3972
  · intro h
    exact atomReplay3973
  · intro h
    exact atomReplay3974
  · intro h
    exact atomReplay3975
  · intro h
    exact atomReplay3976
  · intro h
    exact atomReplay3977
  · intro h
    exact atomReplay3978
  · intro h
    exact atomReplay3979
  · intro h
    exact atomReplay3980
  · intro h
    exact atomReplay3981
  · intro h
    exact atomReplay3982
  · intro h
    exact atomReplay3983
  · intro h
    exact atomReplay3984
  · intro h
    exact atomReplay3985
  · intro h
    exact atomReplay3986
  · intro h
    exact atomReplay3987
  · intro h
    exact atomReplay3988
  · intro h
    exact atomReplay3989
  · intro h
    exact atomReplay3990
  · intro h
    exact atomReplay3991
  · intro h
    exact atomReplay3992
  · intro h
    exact atomReplay3993
  · intro h
    exact atomReplay3994
  · intro h
    exact atomReplay3995
  · intro h
    exact atomReplay3996
  · intro h
    exact atomReplay3997
  · intro h
    exact atomReplay3998
  · intro h
    exact atomReplay3999
end Frankl.CertificateFeature
