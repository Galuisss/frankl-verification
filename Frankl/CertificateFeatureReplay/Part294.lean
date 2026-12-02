import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part294
import Frankl.CertificateFeatureReplay.Part292
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9408_0_0j0 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t0
private theorem n9408_0_0j1 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t1
private theorem n9408_0_0j2 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t2
private theorem n9408_0_0j3 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t3
private theorem n9408_0_0j5 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t5
private theorem n9408_0_0j6 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9408_0_0v (fun _ => activeSpan135) n9408_0_0t6
private theorem n9408_0_0j7 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t7
private theorem n9408_0_0j8 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t8
private theorem n9408_0_0j9 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9408_0_0v (by simp) n9408_0_0t9
private theorem n9408_0_0j4 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9408_valid endpointValue9409_valid endpointPass9408_4
private theorem n9408_0_0j10 : SpanFeatureComponent (atomOwner ⟨9408,by decide⟩) 135 (⟨2220799,3276800,by decide,by decide⟩ : ℚ) (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9408_valid endpointValue9409_valid endpointPass9408_10
theorem atomReplay9408 : Numerics.SpanFeatureBounds (atomOwner ⟨9408,by decide⟩) (atomSpan ⟨9408,by decide⟩) (atomLeft ⟨9408,by decide⟩) (atomRight ⟨9408,by decide⟩) := by
  have hs : atomSpan ⟨9408,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9408,by decide⟩ = (⟨2220799,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9408,by decide⟩ = (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9408_0_0j0
  · exact n9408_0_0j1
  · exact n9408_0_0j2
  · exact n9408_0_0j3
  · exact n9408_0_0j4
  · exact n9408_0_0j5
  · exact n9408_0_0j6
  · exact n9408_0_0j7
  · exact n9408_0_0j8
  · exact n9408_0_0j9
  · exact n9408_0_0j10
private theorem n9409_0_0j0 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t0
private theorem n9409_0_0j1 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t1
private theorem n9409_0_0j2 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t2
private theorem n9409_0_0j3 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t3
private theorem n9409_0_0j5 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t5
private theorem n9409_0_0j6 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9409_0_0v (fun _ => activeSpan135) n9409_0_0t6
private theorem n9409_0_0j7 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t7
private theorem n9409_0_0j8 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t8
private theorem n9409_0_0j9 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9409_0_0v (by simp) n9409_0_0t9
private theorem n9409_0_0j4 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9409_valid endpointValue9410_valid endpointPass9409_4
private theorem n9409_0_0j10 : SpanFeatureComponent (atomOwner ⟨9409,by decide⟩) 135 (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9409_valid endpointValue9410_valid endpointPass9409_10
theorem atomReplay9409 : Numerics.SpanFeatureBounds (atomOwner ⟨9409,by decide⟩) (atomSpan ⟨9409,by decide⟩) (atomLeft ⟨9409,by decide⟩) (atomRight ⟨9409,by decide⟩) := by
  have hs : atomSpan ⟨9409,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9409,by decide⟩ = (⟨30700765943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9409,by decide⟩ = (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9409_0_0j0
  · exact n9409_0_0j1
  · exact n9409_0_0j2
  · exact n9409_0_0j3
  · exact n9409_0_0j4
  · exact n9409_0_0j5
  · exact n9409_0_0j6
  · exact n9409_0_0j7
  · exact n9409_0_0j8
  · exact n9409_0_0j9
  · exact n9409_0_0j10
private theorem n9410_0_0j0 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t0
private theorem n9410_0_0j1 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t1
private theorem n9410_0_0j2 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t2
private theorem n9410_0_0j3 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t3
private theorem n9410_0_0j5 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t5
private theorem n9410_0_0j6 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9410_0_0v (fun _ => activeSpan135) n9410_0_0t6
private theorem n9410_0_0j7 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t7
private theorem n9410_0_0j8 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t8
private theorem n9410_0_0j9 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9410_0_0v (by simp) n9410_0_0t9
private theorem n9410_0_0j4 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9410_valid endpointValue9411_valid endpointPass9410_4
private theorem n9410_0_0j10 : SpanFeatureComponent (atomOwner ⟨9410,by decide⟩) 135 (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9410_valid endpointValue9411_valid endpointPass9410_10
theorem atomReplay9410 : Numerics.SpanFeatureBounds (atomOwner ⟨9410,by decide⟩) (atomSpan ⟨9410,by decide⟩) (atomLeft ⟨9410,by decide⟩) (atomRight ⟨9410,by decide⟩) := by
  have hs : atomSpan ⟨9410,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9410,by decide⟩ = (⟨767530159,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9410,by decide⟩ = (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9410_0_0j0
  · exact n9410_0_0j1
  · exact n9410_0_0j2
  · exact n9410_0_0j3
  · exact n9410_0_0j4
  · exact n9410_0_0j5
  · exact n9410_0_0j6
  · exact n9410_0_0j7
  · exact n9410_0_0j8
  · exact n9410_0_0j9
  · exact n9410_0_0j10
private theorem n9411_0_0j0 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t0
private theorem n9411_0_0j1 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t1
private theorem n9411_0_0j2 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t2
private theorem n9411_0_0j3 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t3
private theorem n9411_0_0j5 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t5
private theorem n9411_0_0j6 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9411_0_0v (fun _ => activeSpan135) n9411_0_0t6
private theorem n9411_0_0j7 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t7
private theorem n9411_0_0j8 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t8
private theorem n9411_0_0j9 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9411_0_0v (by simp) n9411_0_0t9
private theorem n9411_0_0j4 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9411_valid endpointValue9412_valid endpointPass9411_4
private theorem n9411_0_0j10 : SpanFeatureComponent (atomOwner ⟨9411,by decide⟩) 135 (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) (⟨95944021,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9411_valid endpointValue9412_valid endpointPass9411_10
theorem atomReplay9411 : Numerics.SpanFeatureBounds (atomOwner ⟨9411,by decide⟩) (atomSpan ⟨9411,by decide⟩) (atomLeft ⟨9411,by decide⟩) (atomRight ⟨9411,by decide⟩) := by
  have hs : atomSpan ⟨9411,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9411,by decide⟩ = (⟨1137098023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9411,by decide⟩ = (⟨95944021,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9411_0_0j0
  · exact n9411_0_0j1
  · exact n9411_0_0j2
  · exact n9411_0_0j3
  · exact n9411_0_0j4
  · exact n9411_0_0j5
  · exact n9411_0_0j6
  · exact n9411_0_0j7
  · exact n9411_0_0j8
  · exact n9411_0_0j9
  · exact n9411_0_0j10
private theorem n9412_0_0j0 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t0
private theorem n9412_0_0j1 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t1
private theorem n9412_0_0j2 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t2
private theorem n9412_0_0j3 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t3
private theorem n9412_0_0j5 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t5
private theorem n9412_0_0j6 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9412_0_0v (fun _ => activeSpan135) n9412_0_0t6
private theorem n9412_0_0j7 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t7
private theorem n9412_0_0j8 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t8
private theorem n9412_0_0j9 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9412_0_0v (by simp) n9412_0_0t9
private theorem n9412_0_0j4 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9412_valid endpointValue9413_valid endpointPass9412_4
private theorem n9412_0_0j10 : SpanFeatureComponent (atomOwner ⟨9412,by decide⟩) 135 (⟨95944021,141557760,by decide,by decide⟩ : ℚ) (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9412_valid endpointValue9413_valid endpointPass9412_10
theorem atomReplay9412 : Numerics.SpanFeatureBounds (atomOwner ⟨9412,by decide⟩) (atomSpan ⟨9412,by decide⟩) (atomLeft ⟨9412,by decide⟩) (atomRight ⟨9412,by decide⟩) := by
  have hs : atomSpan ⟨9412,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9412,by decide⟩ = (⟨95944021,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9412,by decide⟩ = (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9412_0_0j0
  · exact n9412_0_0j1
  · exact n9412_0_0j2
  · exact n9412_0_0j3
  · exact n9412_0_0j4
  · exact n9412_0_0j5
  · exact n9412_0_0j6
  · exact n9412_0_0j7
  · exact n9412_0_0j8
  · exact n9412_0_0j9
  · exact n9412_0_0j10
private theorem n9413_0_0j0 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t0
private theorem n9413_0_0j1 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t1
private theorem n9413_0_0j2 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t2
private theorem n9413_0_0j3 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t3
private theorem n9413_0_0j5 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t5
private theorem n9413_0_0j6 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9413_0_0v (fun _ => activeSpan135) n9413_0_0t6
private theorem n9413_0_0j7 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t7
private theorem n9413_0_0j8 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t8
private theorem n9413_0_0j9 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9413_0_0v (by simp) n9413_0_0t9
private theorem n9413_0_0j4 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9413_valid endpointValue9414_valid endpointPass9413_4
private theorem n9413_0_0j10 : SpanFeatureComponent (atomOwner ⟨9413,by decide⟩) 135 (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) (⟨142143363,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9413_valid endpointValue9414_valid endpointPass9413_10
theorem atomReplay9413 : Numerics.SpanFeatureBounds (atomOwner ⟨9413,by decide⟩) (atomSpan ⟨9413,by decide⟩) (atomLeft ⟨9413,by decide⟩) (atomRight ⟨9413,by decide⟩) := by
  have hs : atomSpan ⟨9413,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9413,by decide⟩ = (⟨30702526651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9413,by decide⟩ = (⟨142143363,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9413_0_0j0
  · exact n9413_0_0j1
  · exact n9413_0_0j2
  · exact n9413_0_0j3
  · exact n9413_0_0j4
  · exact n9413_0_0j5
  · exact n9413_0_0j6
  · exact n9413_0_0j7
  · exact n9413_0_0j8
  · exact n9413_0_0j9
  · exact n9413_0_0j10
private theorem n9414_0_0j0 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t0
private theorem n9414_0_0j1 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t1
private theorem n9414_0_0j2 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t2
private theorem n9414_0_0j3 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t3
private theorem n9414_0_0j5 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t5
private theorem n9414_0_0j6 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9414_0_0v (fun _ => activeSpan135) n9414_0_0t6
private theorem n9414_0_0j7 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t7
private theorem n9414_0_0j8 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t8
private theorem n9414_0_0j9 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9414_0_0v (by simp) n9414_0_0t9
private theorem n9414_0_0j4 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9414_valid endpointValue9415_valid endpointPass9414_4
private theorem n9414_0_0j10 : SpanFeatureComponent (atomOwner ⟨9414,by decide⟩) 135 (⟨142143363,209715200,by decide,by decide⟩ : ℚ) (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9414_valid endpointValue9415_valid endpointPass9414_10
theorem atomReplay9414 : Numerics.SpanFeatureBounds (atomOwner ⟨9414,by decide⟩) (atomSpan ⟨9414,by decide⟩) (atomLeft ⟨9414,by decide⟩) (atomRight ⟨9414,by decide⟩) := by
  have hs : atomSpan ⟨9414,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9414,by decide⟩ = (⟨142143363,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9414,by decide⟩ = (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9414_0_0j0
  · exact n9414_0_0j1
  · exact n9414_0_0j2
  · exact n9414_0_0j3
  · exact n9414_0_0j4
  · exact n9414_0_0j5
  · exact n9414_0_0j6
  · exact n9414_0_0j7
  · exact n9414_0_0j8
  · exact n9414_0_0j9
  · exact n9414_0_0j10
private theorem n9415_0_0j0 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t0
private theorem n9415_0_0j1 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t1
private theorem n9415_0_0j2 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t2
private theorem n9415_0_0j3 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t3
private theorem n9415_0_0j5 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t5
private theorem n9415_0_0j6 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9415_0_0v (fun _ => activeSpan135) n9415_0_0t6
private theorem n9415_0_0j7 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t7
private theorem n9415_0_0j8 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t8
private theorem n9415_0_0j9 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9415_0_0v (by simp) n9415_0_0t9
private theorem n9415_0_0j4 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9415_valid endpointValue9416_valid endpointPass9415_4
private theorem n9415_0_0j10 : SpanFeatureComponent (atomOwner ⟨9415,by decide⟩) 135 (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) (⟨937007,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9415_valid endpointValue9416_valid endpointPass9415_10
theorem atomReplay9415 : Numerics.SpanFeatureBounds (atomOwner ⟨9415,by decide⟩) (atomSpan ⟨9415,by decide⟩) (atomLeft ⟨9415,by decide⟩) (atomRight ⟨9415,by decide⟩) := by
  have hs : atomSpan ⟨9415,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9415,by decide⟩ = (⟨6140681197,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9415,by decide⟩ = (⟨937007,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9415_0_0j0
  · exact n9415_0_0j1
  · exact n9415_0_0j2
  · exact n9415_0_0j3
  · exact n9415_0_0j4
  · exact n9415_0_0j5
  · exact n9415_0_0j6
  · exact n9415_0_0j7
  · exact n9415_0_0j8
  · exact n9415_0_0j9
  · exact n9415_0_0j10
private theorem n9416_0_0j0 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t0
private theorem n9416_0_0j1 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t1
private theorem n9416_0_0j2 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t2
private theorem n9416_0_0j3 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t3
private theorem n9416_0_0j5 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t5
private theorem n9416_0_0j6 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9416_0_0v (fun _ => activeSpan135) n9416_0_0t6
private theorem n9416_0_0j7 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t7
private theorem n9416_0_0j8 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t8
private theorem n9416_0_0j9 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9416_0_0v (by simp) n9416_0_0t9
private theorem n9416_0_0j4 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9416_valid endpointValue9417_valid endpointPass9416_4
private theorem n9416_0_0j10 : SpanFeatureComponent (atomOwner ⟨9416,by decide⟩) 135 (⟨937007,1382400,by decide,by decide⟩ : ℚ) (⟨45487829,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9416_valid endpointValue9417_valid endpointPass9416_10
theorem atomReplay9416 : Numerics.SpanFeatureBounds (atomOwner ⟨9416,by decide⟩) (atomSpan ⟨9416,by decide⟩) (atomLeft ⟨9416,by decide⟩) (atomRight ⟨9416,by decide⟩) := by
  have hs : atomSpan ⟨9416,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9416,by decide⟩ = (⟨937007,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9416,by decide⟩ = (⟨45487829,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9416_0_0j0
  · exact n9416_0_0j1
  · exact n9416_0_0j2
  · exact n9416_0_0j3
  · exact n9416_0_0j4
  · exact n9416_0_0j5
  · exact n9416_0_0j6
  · exact n9416_0_0j7
  · exact n9416_0_0j8
  · exact n9416_0_0j9
  · exact n9416_0_0j10
private theorem n9417_0_0j0 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t0
private theorem n9417_0_0j1 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t1
private theorem n9417_0_0j2 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t2
private theorem n9417_0_0j3 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t3
private theorem n9417_0_0j5 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t5
private theorem n9417_0_0j6 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9417_0_0v (fun _ => activeSpan135) n9417_0_0t6
private theorem n9417_0_0j7 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t7
private theorem n9417_0_0j8 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t8
private theorem n9417_0_0j9 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9417_0_0v (by simp) n9417_0_0t9
private theorem n9417_0_0j4 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9417_valid endpointValue9418_valid endpointPass9417_4
private theorem n9417_0_0j10 : SpanFeatureComponent (atomOwner ⟨9417,by decide⟩) 135 (⟨45487829,67108864,by decide,by decide⟩ : ℚ) (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9417_valid endpointValue9418_valid endpointPass9417_10
theorem atomReplay9417 : Numerics.SpanFeatureBounds (atomOwner ⟨9417,by decide⟩) (atomSpan ⟨9417,by decide⟩) (atomLeft ⟨9417,by decide⟩) (atomRight ⟨9417,by decide⟩) := by
  have hs : atomSpan ⟨9417,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9417,by decide⟩ = (⟨45487829,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9417,by decide⟩ = (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9417_0_0j0
  · exact n9417_0_0j1
  · exact n9417_0_0j2
  · exact n9417_0_0j3
  · exact n9417_0_0j4
  · exact n9417_0_0j5
  · exact n9417_0_0j6
  · exact n9417_0_0j7
  · exact n9417_0_0j8
  · exact n9417_0_0j9
  · exact n9417_0_0j10
private theorem n9418_0_0j0 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t0
private theorem n9418_0_0j1 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t1
private theorem n9418_0_0j2 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t2
private theorem n9418_0_0j3 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t3
private theorem n9418_0_0j5 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t5
private theorem n9418_0_0j6 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9418_0_0v (fun _ => activeSpan135) n9418_0_0t6
private theorem n9418_0_0j7 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t7
private theorem n9418_0_0j8 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t8
private theorem n9418_0_0j9 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9418_0_0v (by simp) n9418_0_0t9
private theorem n9418_0_0j4 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9418_valid endpointValue9419_valid endpointPass9418_4
private theorem n9418_0_0j10 : SpanFeatureComponent (atomOwner ⟨9418,by decide⟩) 135 (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9418_valid endpointValue9419_valid endpointPass9418_10
theorem atomReplay9418 : Numerics.SpanFeatureBounds (atomOwner ⟨9418,by decide⟩) (atomSpan ⟨9418,by decide⟩) (atomLeft ⟨9418,by decide⟩) (atomRight ⟨9418,by decide⟩) := by
  have hs : atomSpan ⟨9418,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9418,by decide⟩ = (⟨3838090447,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9418,by decide⟩ = (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9418_0_0j0
  · exact n9418_0_0j1
  · exact n9418_0_0j2
  · exact n9418_0_0j3
  · exact n9418_0_0j4
  · exact n9418_0_0j5
  · exact n9418_0_0j6
  · exact n9418_0_0j7
  · exact n9418_0_0j8
  · exact n9418_0_0j9
  · exact n9418_0_0j10
private theorem n9419_0_0j0 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t0
private theorem n9419_0_0j1 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t1
private theorem n9419_0_0j2 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t2
private theorem n9419_0_0j3 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t3
private theorem n9419_0_0j5 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t5
private theorem n9419_0_0j6 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9419_0_0v (fun _ => activeSpan135) n9419_0_0t6
private theorem n9419_0_0j7 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t7
private theorem n9419_0_0j8 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t8
private theorem n9419_0_0j9 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9419_0_0v (by simp) n9419_0_0t9
private theorem n9419_0_0j4 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9419_valid endpointValue9420_valid endpointPass9419_4
private theorem n9419_0_0j10 : SpanFeatureComponent (atomOwner ⟨9419,by decide⟩) 135 (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) (⟨3553889,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9419_valid endpointValue9420_valid endpointPass9419_10
theorem atomReplay9419 : Numerics.SpanFeatureBounds (atomOwner ⟨9419,by decide⟩) (atomSpan ⟨9419,by decide⟩) (atomLeft ⟨9419,by decide⟩) (atomRight ⟨9419,by decide⟩) := by
  have hs : atomSpan ⟨9419,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9419,by decide⟩ = (⟨30705162373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9419,by decide⟩ = (⟨3553889,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9419_0_0j0
  · exact n9419_0_0j1
  · exact n9419_0_0j2
  · exact n9419_0_0j3
  · exact n9419_0_0j4
  · exact n9419_0_0j5
  · exact n9419_0_0j6
  · exact n9419_0_0j7
  · exact n9419_0_0j8
  · exact n9419_0_0j9
  · exact n9419_0_0j10
private theorem n9420_0_0j0 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t0
private theorem n9420_0_0j1 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t1
private theorem n9420_0_0j2 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t2
private theorem n9420_0_0j3 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t3
private theorem n9420_0_0j5 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t5
private theorem n9420_0_0j6 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9420_0_0v (fun _ => activeSpan135) n9420_0_0t6
private theorem n9420_0_0j7 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t7
private theorem n9420_0_0j8 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t8
private theorem n9420_0_0j9 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9420_0_0v (by simp) n9420_0_0t9
private theorem n9420_0_0j4 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9420_valid endpointValue9421_valid endpointPass9420_4
private theorem n9420_0_0j10 : SpanFeatureComponent (atomOwner ⟨9420,by decide⟩) 135 (⟨3553889,5242880,by decide,by decide⟩ : ℚ) (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9420_valid endpointValue9421_valid endpointPass9420_10
theorem atomReplay9420 : Numerics.SpanFeatureBounds (atomOwner ⟨9420,by decide⟩) (atomSpan ⟨9420,by decide⟩) (atomLeft ⟨9420,by decide⟩) (atomRight ⟨9420,by decide⟩) := by
  have hs : atomSpan ⟨9420,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9420,by decide⟩ = (⟨3553889,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9420,by decide⟩ = (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9420_0_0j0
  · exact n9420_0_0j1
  · exact n9420_0_0j2
  · exact n9420_0_0j3
  · exact n9420_0_0j4
  · exact n9420_0_0j5
  · exact n9420_0_0j6
  · exact n9420_0_0j7
  · exact n9420_0_0j8
  · exact n9420_0_0j9
  · exact n9420_0_0j10
private theorem n9421_0_0j0 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t0
private theorem n9421_0_0j1 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t1
private theorem n9421_0_0j2 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t2
private theorem n9421_0_0j3 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t3
private theorem n9421_0_0j5 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t5
private theorem n9421_0_0j6 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9421_0_0v (fun _ => activeSpan135) n9421_0_0t6
private theorem n9421_0_0j7 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t7
private theorem n9421_0_0j8 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t8
private theorem n9421_0_0j9 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9421_0_0v (by simp) n9421_0_0t9
private theorem n9421_0_0j4 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9421_valid endpointValue9422_valid endpointPass9421_4
private theorem n9421_0_0j10 : SpanFeatureComponent (atomOwner ⟨9421,by decide⟩) 135 (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9421_valid endpointValue9422_valid endpointPass9421_10
theorem atomReplay9421 : Numerics.SpanFeatureBounds (atomOwner ⟨9421,by decide⟩) (atomSpan ⟨9421,by decide⟩) (atomLeft ⟨9421,by decide⟩) (atomRight ⟨9421,by decide⟩) := by
  have hs : atomSpan ⟨9421,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9421,by decide⟩ = (⟨30706039331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9421,by decide⟩ = (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9421_0_0j0
  · exact n9421_0_0j1
  · exact n9421_0_0j2
  · exact n9421_0_0j3
  · exact n9421_0_0j4
  · exact n9421_0_0j5
  · exact n9421_0_0j6
  · exact n9421_0_0j7
  · exact n9421_0_0j8
  · exact n9421_0_0j9
  · exact n9421_0_0j10
private theorem n9422_0_0j0 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t0
private theorem n9422_0_0j1 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t1
private theorem n9422_0_0j2 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t2
private theorem n9422_0_0j3 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t3
private theorem n9422_0_0j5 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t5
private theorem n9422_0_0j6 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9422_0_0v (fun _ => activeSpan135) n9422_0_0t6
private theorem n9422_0_0j7 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t7
private theorem n9422_0_0j8 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t8
private theorem n9422_0_0j9 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9422_0_0v (by simp) n9422_0_0t9
private theorem n9422_0_0j4 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9422_valid endpointValue9423_valid endpointPass9422_4
private theorem n9422_0_0j10 : SpanFeatureComponent (atomOwner ⟨9422,by decide⟩) 135 (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9422_valid endpointValue9423_valid endpointPass9422_10
theorem atomReplay9422 : Numerics.SpanFeatureBounds (atomOwner ⟨9422,by decide⟩) (atomSpan ⟨9422,by decide⟩) (atomLeft ⟨9422,by decide⟩) (atomRight ⟨9422,by decide⟩) := by
  have hs : atomSpan ⟨9422,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9422,by decide⟩ = (⟨767661937,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9422,by decide⟩ = (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9422_0_0j0
  · exact n9422_0_0j1
  · exact n9422_0_0j2
  · exact n9422_0_0j3
  · exact n9422_0_0j4
  · exact n9422_0_0j5
  · exact n9422_0_0j6
  · exact n9422_0_0j7
  · exact n9422_0_0j8
  · exact n9422_0_0j9
  · exact n9422_0_0j10
private theorem n9423_0_0j0 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t0
private theorem n9423_0_0j1 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t1
private theorem n9423_0_0j2 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t2
private theorem n9423_0_0j3 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t3
private theorem n9423_0_0j5 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t5
private theorem n9423_0_0j6 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9423_0_0v (fun _ => activeSpan135) n9423_0_0t6
private theorem n9423_0_0j7 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t7
private theorem n9423_0_0j8 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t8
private theorem n9423_0_0j9 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9423_0_0v (by simp) n9423_0_0t9
private theorem n9423_0_0j4 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9423_valid endpointValue9424_valid endpointPass9423_4
private theorem n9423_0_0j10 : SpanFeatureComponent (atomOwner ⟨9423,by decide⟩) 135 (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) (⟨59975299,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9423_valid endpointValue9424_valid endpointPass9423_10
theorem atomReplay9423 : Numerics.SpanFeatureBounds (atomOwner ⟨9423,by decide⟩) (atomSpan ⟨9423,by decide⟩) (atomLeft ⟨9423,by decide⟩) (atomRight ⟨9423,by decide⟩) := by
  have hs : atomSpan ⟨9423,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9423,by decide⟩ = (⟨1137293163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9423,by decide⟩ = (⟨59975299,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9423_0_0j0
  · exact n9423_0_0j1
  · exact n9423_0_0j2
  · exact n9423_0_0j3
  · exact n9423_0_0j4
  · exact n9423_0_0j5
  · exact n9423_0_0j6
  · exact n9423_0_0j7
  · exact n9423_0_0j8
  · exact n9423_0_0j9
  · exact n9423_0_0j10
private theorem n9424_0_0j0 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t0
private theorem n9424_0_0j1 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t1
private theorem n9424_0_0j2 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t2
private theorem n9424_0_0j3 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t3
private theorem n9424_0_0j5 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t5
private theorem n9424_0_0j6 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9424_0_0v (fun _ => activeSpan135) n9424_0_0t6
private theorem n9424_0_0j7 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t7
private theorem n9424_0_0j8 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t8
private theorem n9424_0_0j9 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9424_0_0v (by simp) n9424_0_0t9
private theorem n9424_0_0j4 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9424_valid endpointValue9425_valid endpointPass9424_4
private theorem n9424_0_0j10 : SpanFeatureComponent (atomOwner ⟨9424,by decide⟩) 135 (⟨59975299,88473600,by decide,by decide⟩ : ℚ) (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9424_valid endpointValue9425_valid endpointPass9424_10
theorem atomReplay9424 : Numerics.SpanFeatureBounds (atomOwner ⟨9424,by decide⟩) (atomSpan ⟨9424,by decide⟩) (atomLeft ⟨9424,by decide⟩) (atomRight ⟨9424,by decide⟩) := by
  have hs : atomSpan ⟨9424,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9424,by decide⟩ = (⟨59975299,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9424,by decide⟩ = (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9424_0_0j0
  · exact n9424_0_0j1
  · exact n9424_0_0j2
  · exact n9424_0_0j3
  · exact n9424_0_0j4
  · exact n9424_0_0j5
  · exact n9424_0_0j6
  · exact n9424_0_0j7
  · exact n9424_0_0j8
  · exact n9424_0_0j9
  · exact n9424_0_0j10
private theorem n9425_0_0j0 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t0
private theorem n9425_0_0j1 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t1
private theorem n9425_0_0j2 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t2
private theorem n9425_0_0j3 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t3
private theorem n9425_0_0j5 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t5
private theorem n9425_0_0j6 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9425_0_0v (fun _ => activeSpan135) n9425_0_0t6
private theorem n9425_0_0j7 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t7
private theorem n9425_0_0j8 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t8
private theorem n9425_0_0j9 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9425_0_0v (by simp) n9425_0_0t9
private theorem n9425_0_0j4 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9425_valid endpointValue9426_valid endpointPass9425_4
private theorem n9425_0_0j10 : SpanFeatureComponent (atomOwner ⟨9425,by decide⟩) 135 (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) (⟨142167721,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9425_valid endpointValue9426_valid endpointPass9425_10
theorem atomReplay9425 : Numerics.SpanFeatureBounds (atomOwner ⟨9425,by decide⟩) (atomSpan ⟨9425,by decide⟩) (atomLeft ⟨9425,by decide⟩) (atomRight ⟨9425,by decide⟩) := by
  have hs : atomSpan ⟨9425,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9425,by decide⟩ = (⟨6141558107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9425,by decide⟩ = (⟨142167721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9425_0_0j0
  · exact n9425_0_0j1
  · exact n9425_0_0j2
  · exact n9425_0_0j3
  · exact n9425_0_0j4
  · exact n9425_0_0j5
  · exact n9425_0_0j6
  · exact n9425_0_0j7
  · exact n9425_0_0j8
  · exact n9425_0_0j9
  · exact n9425_0_0j10
private theorem n9426_0_0j0 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t0
private theorem n9426_0_0j1 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t1
private theorem n9426_0_0j2 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t2
private theorem n9426_0_0j3 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t3
private theorem n9426_0_0j5 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t5
private theorem n9426_0_0j6 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9426_0_0v (fun _ => activeSpan135) n9426_0_0t6
private theorem n9426_0_0j7 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t7
private theorem n9426_0_0j8 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t8
private theorem n9426_0_0j9 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9426_0_0v (by simp) n9426_0_0t9
private theorem n9426_0_0j4 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9426_valid endpointValue9427_valid endpointPass9426_4
private theorem n9426_0_0j10 : SpanFeatureComponent (atomOwner ⟨9426,by decide⟩) 135 (⟨142167721,209715200,by decide,by decide⟩ : ℚ) (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9426_valid endpointValue9427_valid endpointPass9426_10
theorem atomReplay9426 : Numerics.SpanFeatureBounds (atomOwner ⟨9426,by decide⟩) (atomSpan ⟨9426,by decide⟩) (atomLeft ⟨9426,by decide⟩) (atomRight ⟨9426,by decide⟩) := by
  have hs : atomSpan ⟨9426,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9426,by decide⟩ = (⟨142167721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9426,by decide⟩ = (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9426_0_0j0
  · exact n9426_0_0j1
  · exact n9426_0_0j2
  · exact n9426_0_0j3
  · exact n9426_0_0j4
  · exact n9426_0_0j5
  · exact n9426_0_0j6
  · exact n9426_0_0j7
  · exact n9426_0_0j8
  · exact n9426_0_0j9
  · exact n9426_0_0j10
private theorem n9427_0_0j0 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t0
private theorem n9427_0_0j1 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t1
private theorem n9427_0_0j2 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t2
private theorem n9427_0_0j3 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t3
private theorem n9427_0_0j5 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t5
private theorem n9427_0_0j6 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9427_0_0v (fun _ => activeSpan135) n9427_0_0t6
private theorem n9427_0_0j7 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t7
private theorem n9427_0_0j8 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t8
private theorem n9427_0_0j9 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9427_0_0v (by simp) n9427_0_0t9
private theorem n9427_0_0j4 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9427_valid endpointValue9428_valid endpointPass9427_4
private theorem n9427_0_0j10 : SpanFeatureComponent (atomOwner ⟨9427,by decide⟩) 135 (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) (⟨479829709,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9427_valid endpointValue9428_valid endpointPass9427_10
theorem atomReplay9427 : Numerics.SpanFeatureBounds (atomOwner ⟨9427,by decide⟩) (atomSpan ⟨9427,by decide⟩) (atomLeft ⟨9427,by decide⟩) (atomRight ⟨9427,by decide⟩) := by
  have hs : atomSpan ⟨9427,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9427,by decide⟩ = (⟨6141732937,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9427,by decide⟩ = (⟨479829709,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9427_0_0j0
  · exact n9427_0_0j1
  · exact n9427_0_0j2
  · exact n9427_0_0j3
  · exact n9427_0_0j4
  · exact n9427_0_0j5
  · exact n9427_0_0j6
  · exact n9427_0_0j7
  · exact n9427_0_0j8
  · exact n9427_0_0j9
  · exact n9427_0_0j10
private theorem n9428_0_0j0 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t0
private theorem n9428_0_0j1 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t1
private theorem n9428_0_0j2 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t2
private theorem n9428_0_0j3 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t3
private theorem n9428_0_0j5 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t5
private theorem n9428_0_0j6 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9428_0_0v (fun _ => activeSpan135) n9428_0_0t6
private theorem n9428_0_0j7 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t7
private theorem n9428_0_0j8 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t8
private theorem n9428_0_0j9 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9428_0_0v (by simp) n9428_0_0t9
private theorem n9428_0_0j4 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9428_valid endpointValue9429_valid endpointPass9428_4
private theorem n9428_0_0j10 : SpanFeatureComponent (atomOwner ⟨9428,by decide⟩) 135 (⟨479829709,707788800,by decide,by decide⟩ : ℚ) (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9428_valid endpointValue9429_valid endpointPass9428_10
theorem atomReplay9428 : Numerics.SpanFeatureBounds (atomOwner ⟨9428,by decide⟩) (atomSpan ⟨9428,by decide⟩) (atomLeft ⟨9428,by decide⟩) (atomRight ⟨9428,by decide⟩) := by
  have hs : atomSpan ⟨9428,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9428,by decide⟩ = (⟨479829709,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9428,by decide⟩ = (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9428_0_0j0
  · exact n9428_0_0j1
  · exact n9428_0_0j2
  · exact n9428_0_0j3
  · exact n9428_0_0j4
  · exact n9428_0_0j5
  · exact n9428_0_0j6
  · exact n9428_0_0j7
  · exact n9428_0_0j8
  · exact n9428_0_0j9
  · exact n9428_0_0j10
private theorem n9429_0_0j0 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t0
private theorem n9429_0_0j1 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t1
private theorem n9429_0_0j2 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t2
private theorem n9429_0_0j3 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t3
private theorem n9429_0_0j5 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t5
private theorem n9429_0_0j6 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9429_0_0v (fun _ => activeSpan135) n9429_0_0t6
private theorem n9429_0_0j7 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t7
private theorem n9429_0_0j8 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t8
private theorem n9429_0_0j9 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9429_0_0v (by simp) n9429_0_0t9
private theorem n9429_0_0j4 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9429_valid endpointValue9430_valid endpointPass9429_4
private theorem n9429_0_0j10 : SpanFeatureComponent (atomOwner ⟨9429,by decide⟩) 135 (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9429_valid endpointValue9430_valid endpointPass9429_10
theorem atomReplay9429 : Numerics.SpanFeatureBounds (atomOwner ⟨9429,by decide⟩) (atomSpan ⟨9429,by decide⟩) (atomLeft ⟨9429,by decide⟩) (atomRight ⟨9429,by decide⟩) := by
  have hs : atomSpan ⟨9429,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9429,by decide⟩ = (⟨1137390289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9429,by decide⟩ = (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9429_0_0j0
  · exact n9429_0_0j1
  · exact n9429_0_0j2
  · exact n9429_0_0j3
  · exact n9429_0_0j4
  · exact n9429_0_0j5
  · exact n9429_0_0j6
  · exact n9429_0_0j7
  · exact n9429_0_0j8
  · exact n9429_0_0j9
  · exact n9429_0_0j10
private theorem n9430_0_0j0 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t0
private theorem n9430_0_0j1 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t1
private theorem n9430_0_0j2 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t2
private theorem n9430_0_0j3 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t3
private theorem n9430_0_0j5 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t5
private theorem n9430_0_0j6 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9430_0_0v (fun _ => activeSpan135) n9430_0_0t6
private theorem n9430_0_0j7 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t7
private theorem n9430_0_0j8 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t8
private theorem n9430_0_0j9 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9430_0_0v (by simp) n9430_0_0t9
private theorem n9430_0_0j4 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9430_valid endpointValue9431_valid endpointPass9430_4
private theorem n9430_0_0j10 : SpanFeatureComponent (atomOwner ⟨9430,by decide⟩) 135 (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9430_valid endpointValue9431_valid endpointPass9430_10
theorem atomReplay9430 : Numerics.SpanFeatureBounds (atomOwner ⟨9430,by decide⟩) (atomSpan ⟨9430,by decide⟩) (atomLeft ⟨9430,by decide⟩) (atomRight ⟨9430,by decide⟩) := by
  have hs : atomSpan ⟨9430,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9430,by decide⟩ = (⟨767749349,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9430,by decide⟩ = (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9430_0_0j0
  · exact n9430_0_0j1
  · exact n9430_0_0j2
  · exact n9430_0_0j3
  · exact n9430_0_0j4
  · exact n9430_0_0j5
  · exact n9430_0_0j6
  · exact n9430_0_0j7
  · exact n9430_0_0j8
  · exact n9430_0_0j9
  · exact n9430_0_0j10
private theorem n9431_0_0j0 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t0
private theorem n9431_0_0j1 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t1
private theorem n9431_0_0j2 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t2
private theorem n9431_0_0j3 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t3
private theorem n9431_0_0j5 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t5
private theorem n9431_0_0j6 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9431_0_0v (fun _ => activeSpan135) n9431_0_0t6
private theorem n9431_0_0j7 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t7
private theorem n9431_0_0j8 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t8
private theorem n9431_0_0j9 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9431_0_0v (by simp) n9431_0_0t9
private theorem n9431_0_0j4 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9431_valid endpointValue9432_valid endpointPass9431_4
private theorem n9431_0_0j10 : SpanFeatureComponent (atomOwner ⟨9431,by decide⟩) 135 (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) (⟨55539,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9431_valid endpointValue9432_valid endpointPass9431_10
theorem atomReplay9431 : Numerics.SpanFeatureBounds (atomOwner ⟨9431,by decide⟩) (atomSpan ⟨9431,by decide⟩) (atomLeft ⟨9431,by decide⟩) (atomRight ⟨9431,by decide⟩) := by
  have hs : atomSpan ⟨9431,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9431,by decide⟩ = (⟨30710409841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9431,by decide⟩ = (⟨55539,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9431_0_0j0
  · exact n9431_0_0j1
  · exact n9431_0_0j2
  · exact n9431_0_0j3
  · exact n9431_0_0j4
  · exact n9431_0_0j5
  · exact n9431_0_0j6
  · exact n9431_0_0j7
  · exact n9431_0_0j8
  · exact n9431_0_0j9
  · exact n9431_0_0j10
private theorem n9432_0_0j0 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t0
private theorem n9432_0_0j1 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t1
private theorem n9432_0_0j2 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t2
private theorem n9432_0_0j3 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t3
private theorem n9432_0_0j5 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t5
private theorem n9432_0_0j6 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9432_0_0v (fun _ => activeSpan135) n9432_0_0t6
private theorem n9432_0_0j7 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t7
private theorem n9432_0_0j8 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t8
private theorem n9432_0_0j9 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9432_0_0v (by simp) n9432_0_0t9
private theorem n9432_0_0j4 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9432_valid endpointValue9433_valid endpointPass9432_4
private theorem n9432_0_0j10 : SpanFeatureComponent (atomOwner ⟨9432,by decide⟩) 135 (⟨55539,81920,by decide,by decide⟩ : ℚ) (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9432_valid endpointValue9433_valid endpointPass9432_10
theorem atomReplay9432 : Numerics.SpanFeatureBounds (atomOwner ⟨9432,by decide⟩) (atomSpan ⟨9432,by decide⟩) (atomLeft ⟨9432,by decide⟩) (atomRight ⟨9432,by decide⟩) := by
  have hs : atomSpan ⟨9432,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9432,by decide⟩ = (⟨55539,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9432,by decide⟩ = (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9432_0_0j0
  · exact n9432_0_0j1
  · exact n9432_0_0j2
  · exact n9432_0_0j3
  · exact n9432_0_0j4
  · exact n9432_0_0j5
  · exact n9432_0_0j6
  · exact n9432_0_0j7
  · exact n9432_0_0j8
  · exact n9432_0_0j9
  · exact n9432_0_0j10
private theorem n9433_0_0j0 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t0
private theorem n9433_0_0j1 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t1
private theorem n9433_0_0j2 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t2
private theorem n9433_0_0j3 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t3
private theorem n9433_0_0j5 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t5
private theorem n9433_0_0j6 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9433_0_0v (fun _ => activeSpan135) n9433_0_0t6
private theorem n9433_0_0j7 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t7
private theorem n9433_0_0j8 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t8
private theorem n9433_0_0j9 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9433_0_0v (by simp) n9433_0_0t9
private theorem n9433_0_0j4 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9433_valid endpointValue9434_valid endpointPass9433_4
private theorem n9433_0_0j10 : SpanFeatureComponent (atomOwner ⟨9433,by decide⟩) 135 (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9433_valid endpointValue9434_valid endpointPass9433_10
theorem atomReplay9433 : Numerics.SpanFeatureBounds (atomOwner ⟨9433,by decide⟩) (atomSpan ⟨9433,by decide⟩) (atomLeft ⟨9433,by decide⟩) (atomRight ⟨9433,by decide⟩) := by
  have hs : atomSpan ⟨9433,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9433,by decide⟩ = (⟨30711280751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9433,by decide⟩ = (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9433_0_0j0
  · exact n9433_0_0j1
  · exact n9433_0_0j2
  · exact n9433_0_0j3
  · exact n9433_0_0j4
  · exact n9433_0_0j5
  · exact n9433_0_0j6
  · exact n9433_0_0j7
  · exact n9433_0_0j8
  · exact n9433_0_0j9
  · exact n9433_0_0j10
private theorem n9434_0_0j0 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t0
private theorem n9434_0_0j1 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t1
private theorem n9434_0_0j2 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t2
private theorem n9434_0_0j3 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t3
private theorem n9434_0_0j5 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t5
private theorem n9434_0_0j6 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9434_0_0v (fun _ => activeSpan135) n9434_0_0t6
private theorem n9434_0_0j7 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t7
private theorem n9434_0_0j8 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t8
private theorem n9434_0_0j9 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9434_0_0v (by simp) n9434_0_0t9
private theorem n9434_0_0j4 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9434_valid endpointValue9435_valid endpointPass9434_4
private theorem n9434_0_0j10 : SpanFeatureComponent (atomOwner ⟨9434,by decide⟩) 135 (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) (⟨227497411,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9434_valid endpointValue9435_valid endpointPass9434_10
theorem atomReplay9434 : Numerics.SpanFeatureBounds (atomOwner ⟨9434,by decide⟩) (atomSpan ⟨9434,by decide⟩) (atomLeft ⟨9434,by decide⟩) (atomRight ⟨9434,by decide⟩) := by
  have hs : atomSpan ⟨9434,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9434,by decide⟩ = (⟨3838964471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9434,by decide⟩ = (⟨227497411,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9434_0_0j0
  · exact n9434_0_0j1
  · exact n9434_0_0j2
  · exact n9434_0_0j3
  · exact n9434_0_0j4
  · exact n9434_0_0j5
  · exact n9434_0_0j6
  · exact n9434_0_0j7
  · exact n9434_0_0j8
  · exact n9434_0_0j9
  · exact n9434_0_0j10
private theorem n9435_0_0j0 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t0
private theorem n9435_0_0j1 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t1
private theorem n9435_0_0j2 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t2
private theorem n9435_0_0j3 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t3
private theorem n9435_0_0j5 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t5
private theorem n9435_0_0j6 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9435_0_0v (fun _ => activeSpan135) n9435_0_0t6
private theorem n9435_0_0j7 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t7
private theorem n9435_0_0j8 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t8
private theorem n9435_0_0j9 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9435_0_0v (by simp) n9435_0_0t9
private theorem n9435_0_0j4 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9435_valid endpointValue9436_valid endpointPass9435_4
private theorem n9435_0_0j10 : SpanFeatureComponent (atomOwner ⟨9435,by decide⟩) 135 (⟨227497411,335544320,by decide,by decide⟩ : ℚ) (⟨479884139,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9435_valid endpointValue9436_valid endpointPass9435_10
theorem atomReplay9435 : Numerics.SpanFeatureBounds (atomOwner ⟨9435,by decide⟩) (atomSpan ⟨9435,by decide⟩) (atomLeft ⟨9435,by decide⟩) (atomRight ⟨9435,by decide⟩) := by
  have hs : atomSpan ⟨9435,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9435,by decide⟩ = (⟨227497411,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9435,by decide⟩ = (⟨479884139,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9435_0_0j0
  · exact n9435_0_0j1
  · exact n9435_0_0j2
  · exact n9435_0_0j3
  · exact n9435_0_0j4
  · exact n9435_0_0j5
  · exact n9435_0_0j6
  · exact n9435_0_0j7
  · exact n9435_0_0j8
  · exact n9435_0_0j9
  · exact n9435_0_0j10
private theorem n9436_0_0j0 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t0
private theorem n9436_0_0j1 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t1
private theorem n9436_0_0j2 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t2
private theorem n9436_0_0j3 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t3
private theorem n9436_0_0j5 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t5
private theorem n9436_0_0j6 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9436_0_0v (fun _ => activeSpan135) n9436_0_0t6
private theorem n9436_0_0j7 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t7
private theorem n9436_0_0j8 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t8
private theorem n9436_0_0j9 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9436_0_0v (by simp) n9436_0_0t9
private theorem n9436_0_0j4 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9436_valid endpointValue9437_valid endpointPass9436_4
private theorem n9436_0_0j10 : SpanFeatureComponent (atomOwner ⟨9436,by decide⟩) 135 (⟨479884139,707788800,by decide,by decide⟩ : ℚ) (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9436_valid endpointValue9437_valid endpointPass9436_10
theorem atomReplay9436 : Numerics.SpanFeatureBounds (atomOwner ⟨9436,by decide⟩) (atomSpan ⟨9436,by decide⟩) (atomLeft ⟨9436,by decide⟩) (atomRight ⟨9436,by decide⟩) := by
  have hs : atomSpan ⟨9436,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9436,by decide⟩ = (⟨479884139,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9436,by decide⟩ = (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9436_0_0j0
  · exact n9436_0_0j1
  · exact n9436_0_0j2
  · exact n9436_0_0j3
  · exact n9436_0_0j4
  · exact n9436_0_0j5
  · exact n9436_0_0j6
  · exact n9436_0_0j7
  · exact n9436_0_0j8
  · exact n9436_0_0j9
  · exact n9436_0_0j10
private theorem n9437_0_0j0 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t0
private theorem n9437_0_0j1 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t1
private theorem n9437_0_0j2 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t2
private theorem n9437_0_0j3 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t3
private theorem n9437_0_0j5 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t5
private theorem n9437_0_0j6 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9437_0_0v (fun _ => activeSpan135) n9437_0_0t6
private theorem n9437_0_0j7 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t7
private theorem n9437_0_0j8 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t8
private theorem n9437_0_0j9 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9437_0_0v (by simp) n9437_0_0t9
private theorem n9437_0_0j4 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9437_valid endpointValue9438_valid endpointPass9437_4
private theorem n9437_0_0j10 : SpanFeatureComponent (atomOwner ⟨9437,by decide⟩) 135 (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) (⟨142191911,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9437_valid endpointValue9438_valid endpointPass9437_10
theorem atomReplay9437 : Numerics.SpanFeatureBounds (atomOwner ⟨9437,by decide⟩) (atomSpan ⟨9437,by decide⟩) (atomLeft ⟨9437,by decide⟩) (atomRight ⟨9437,by decide⟩) := by
  have hs : atomSpan ⟨9437,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9437,by decide⟩ = (⟨6142603799,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9437,by decide⟩ = (⟨142191911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9437_0_0j0
  · exact n9437_0_0j1
  · exact n9437_0_0j2
  · exact n9437_0_0j3
  · exact n9437_0_0j4
  · exact n9437_0_0j5
  · exact n9437_0_0j6
  · exact n9437_0_0j7
  · exact n9437_0_0j8
  · exact n9437_0_0j9
  · exact n9437_0_0j10
private theorem n9438_0_0j0 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t0
private theorem n9438_0_0j1 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t1
private theorem n9438_0_0j2 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t2
private theorem n9438_0_0j3 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t3
private theorem n9438_0_0j5 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t5
private theorem n9438_0_0j6 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9438_0_0v (fun _ => activeSpan135) n9438_0_0t6
private theorem n9438_0_0j7 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t7
private theorem n9438_0_0j8 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t8
private theorem n9438_0_0j9 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9438_0_0v (by simp) n9438_0_0t9
private theorem n9438_0_0j4 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9438_valid endpointValue9439_valid endpointPass9438_4
private theorem n9438_0_0j10 : SpanFeatureComponent (atomOwner ⟨9438,by decide⟩) 135 (⟨142191911,209715200,by decide,by decide⟩ : ℚ) (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9438_valid endpointValue9439_valid endpointPass9438_10
theorem atomReplay9438 : Numerics.SpanFeatureBounds (atomOwner ⟨9438,by decide⟩) (atomSpan ⟨9438,by decide⟩) (atomLeft ⟨9438,by decide⟩) (atomRight ⟨9438,by decide⟩) := by
  have hs : atomSpan ⟨9438,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9438,by decide⟩ = (⟨142191911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9438,by decide⟩ = (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9438_0_0j0
  · exact n9438_0_0j1
  · exact n9438_0_0j2
  · exact n9438_0_0j3
  · exact n9438_0_0j4
  · exact n9438_0_0j5
  · exact n9438_0_0j6
  · exact n9438_0_0j7
  · exact n9438_0_0j8
  · exact n9438_0_0j9
  · exact n9438_0_0j10
private theorem n9439_0_0j0 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t0
private theorem n9439_0_0j1 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t1
private theorem n9439_0_0j2 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t2
private theorem n9439_0_0j3 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t3
private theorem n9439_0_0j5 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t5
private theorem n9439_0_0j6 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9439_0_0v (fun _ => activeSpan135) n9439_0_0t6
private theorem n9439_0_0j7 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t7
private theorem n9439_0_0j8 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t8
private theorem n9439_0_0j9 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9439_0_0v (by simp) n9439_0_0t9
private theorem n9439_0_0j4 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9439_valid endpointValue9440_valid endpointPass9439_4
private theorem n9439_0_0j10 : SpanFeatureComponent (atomOwner ⟨9439,by decide⟩) 135 (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) (⟨11997781,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9439_valid endpointValue9440_valid endpointPass9439_10
theorem atomReplay9439 : Numerics.SpanFeatureBounds (atomOwner ⟨9439,by decide⟩) (atomSpan ⟨9439,by decide⟩) (atomLeft ⟨9439,by decide⟩) (atomRight ⟨9439,by decide⟩) := by
  have hs : atomSpan ⟨9439,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9439,by decide⟩ = (⟨30713886233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9439,by decide⟩ = (⟨11997781,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9439_0_0j0
  · exact n9439_0_0j1
  · exact n9439_0_0j2
  · exact n9439_0_0j3
  · exact n9439_0_0j4
  · exact n9439_0_0j5
  · exact n9439_0_0j6
  · exact n9439_0_0j7
  · exact n9439_0_0j8
  · exact n9439_0_0j9
  · exact n9439_0_0j10

theorem replayPart294 : CoversIndices AtomReplayed 9408 9440 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9408 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9408
  · intro h
    exact atomReplay9409
  · intro h
    exact atomReplay9410
  · intro h
    exact atomReplay9411
  · intro h
    exact atomReplay9412
  · intro h
    exact atomReplay9413
  · intro h
    exact atomReplay9414
  · intro h
    exact atomReplay9415
  · intro h
    exact atomReplay9416
  · intro h
    exact atomReplay9417
  · intro h
    exact atomReplay9418
  · intro h
    exact atomReplay9419
  · intro h
    exact atomReplay9420
  · intro h
    exact atomReplay9421
  · intro h
    exact atomReplay9422
  · intro h
    exact atomReplay9423
  · intro h
    exact atomReplay9424
  · intro h
    exact atomReplay9425
  · intro h
    exact atomReplay9426
  · intro h
    exact atomReplay9427
  · intro h
    exact atomReplay9428
  · intro h
    exact atomReplay9429
  · intro h
    exact atomReplay9430
  · intro h
    exact atomReplay9431
  · intro h
    exact atomReplay9432
  · intro h
    exact atomReplay9433
  · intro h
    exact atomReplay9434
  · intro h
    exact atomReplay9435
  · intro h
    exact atomReplay9436
  · intro h
    exact atomReplay9437
  · intro h
    exact atomReplay9438
  · intro h
    exact atomReplay9439
end Frankl.CertificateFeature
