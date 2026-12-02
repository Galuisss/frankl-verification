import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part032
import Frankl.CertificateFeatureReplay.Part030
import Frankl.CertificateActiveSets.Part019
import Frankl.CertificateActiveSets.Part020
import Frankl.CertificateActiveSets.Part021
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part010
import Frankl.CertificateDerivativeRegions.Part011
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1024_0_0j0 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t0
private theorem n1024_0_0j1 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t1
private theorem n1024_0_0j2 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t2
private theorem n1024_0_0j3 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t3
private theorem n1024_0_0j5 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t5
private theorem n1024_0_0j6 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1024_0_0v (fun _ => activeSpan79) n1024_0_0t6
private theorem n1024_0_0j7 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t7
private theorem n1024_0_0j8 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t8
private theorem n1024_0_0j9 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1024_0_0v (by simp) n1024_0_0t9
private theorem n1024_0_0j4 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1024_valid endpointValue1025_valid endpointPass1024_4
private theorem n1024_0_0j10 : SpanFeatureComponent (atomOwner ⟨1024,by decide⟩) 79 (⟨1310673,3276800,by decide,by decide⟩ : ℚ) (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1024_valid endpointValue1025_valid endpointPass1024_10
theorem atomReplay1024 : Numerics.SpanFeatureBounds (atomOwner ⟨1024,by decide⟩) (atomSpan ⟨1024,by decide⟩) (atomLeft ⟨1024,by decide⟩) (atomRight ⟨1024,by decide⟩) := by
  have hs : atomSpan ⟨1024,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1024,by decide⟩ = (⟨1310673,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1024,by decide⟩ = (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1024_0_0j0
  · exact n1024_0_0j1
  · exact n1024_0_0j2
  · exact n1024_0_0j3
  · exact n1024_0_0j4
  · exact n1024_0_0j5
  · exact n1024_0_0j6
  · exact n1024_0_0j7
  · exact n1024_0_0j8
  · exact n1024_0_0j9
  · exact n1024_0_0j10
private theorem n1025_0_0j0 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t0
private theorem n1025_0_0j1 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t1
private theorem n1025_0_0j2 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t2
private theorem n1025_0_0j3 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t3
private theorem n1025_0_0j5 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t5
private theorem n1025_0_0j6 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1025_0_0v (fun _ => activeSpan79) n1025_0_0t6
private theorem n1025_0_0j7 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t7
private theorem n1025_0_0j8 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t8
private theorem n1025_0_0j9 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1025_0_0v (by simp) n1025_0_0t9
private theorem n1025_0_0j4 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1025_valid endpointValue1026_valid endpointPass1025_4
private theorem n1025_0_0j10 : SpanFeatureComponent (atomOwner ⟨1025,by decide⟩) 79 (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1025_valid endpointValue1026_valid endpointPass1025_10
theorem atomReplay1025 : Numerics.SpanFeatureBounds (atomOwner ⟨1025,by decide⟩) (atomSpan ⟨1025,by decide⟩) (atomLeft ⟨1025,by decide⟩) (atomRight ⟨1025,by decide⟩) := by
  have hs : atomSpan ⟨1025,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1025,by decide⟩ = (⟨18118796039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1025,by decide⟩ = (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1025_0_0j0
  · exact n1025_0_0j1
  · exact n1025_0_0j2
  · exact n1025_0_0j3
  · exact n1025_0_0j4
  · exact n1025_0_0j5
  · exact n1025_0_0j6
  · exact n1025_0_0j7
  · exact n1025_0_0j8
  · exact n1025_0_0j9
  · exact n1025_0_0j10
private theorem n1026_0_0j0 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t0
private theorem n1026_0_0j1 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t1
private theorem n1026_0_0j2 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t2
private theorem n1026_0_0j3 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t3
private theorem n1026_0_0j5 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t5
private theorem n1026_0_0j6 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1026_0_0v (fun _ => activeSpan79) n1026_0_0t6
private theorem n1026_0_0j7 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t7
private theorem n1026_0_0j8 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t8
private theorem n1026_0_0j9 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1026_0_0v (by simp) n1026_0_0t9
private theorem n1026_0_0j4 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1026_valid endpointValue1027_valid endpointPass1026_4
private theorem n1026_0_0j10 : SpanFeatureComponent (atomOwner ⟨1026,by decide⟩) 79 (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1026_valid endpointValue1027_valid endpointPass1026_10
theorem atomReplay1026 : Numerics.SpanFeatureBounds (atomOwner ⟨1026,by decide⟩) (atomSpan ⟨1026,by decide⟩) (atomLeft ⟨1026,by decide⟩) (atomRight ⟨1026,by decide⟩) := by
  have hs : atomSpan ⟨1026,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1026,by decide⟩ = (⟨452971159,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1026,by decide⟩ = (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1026_0_0j0
  · exact n1026_0_0j1
  · exact n1026_0_0j2
  · exact n1026_0_0j3
  · exact n1026_0_0j4
  · exact n1026_0_0j5
  · exact n1026_0_0j6
  · exact n1026_0_0j7
  · exact n1026_0_0j8
  · exact n1026_0_0j9
  · exact n1026_0_0j10
private theorem n1027_0_0j0 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t0
private theorem n1027_0_0j1 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t1
private theorem n1027_0_0j2 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t2
private theorem n1027_0_0j3 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t3
private theorem n1027_0_0j5 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t5
private theorem n1027_0_0j6 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1027_0_0v (fun _ => activeSpan79) n1027_0_0t6
private theorem n1027_0_0j7 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t7
private theorem n1027_0_0j8 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t8
private theorem n1027_0_0j9 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1027_0_0v (by simp) n1027_0_0t9
private theorem n1027_0_0j4 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1027_valid endpointValue1028_valid endpointPass1027_4
private theorem n1027_0_0j10 : SpanFeatureComponent (atomOwner ⟨1027,by decide⟩) 79 (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) (⟨56621689,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1027_valid endpointValue1028_valid endpointPass1027_10
theorem atomReplay1027 : Numerics.SpanFeatureBounds (atomOwner ⟨1027,by decide⟩) (atomSpan ⟨1027,by decide⟩) (atomLeft ⟨1027,by decide⟩) (atomRight ⟨1027,by decide⟩) := by
  have hs : atomSpan ⟨1027,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1027,by decide⟩ = (⟨671070167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1027,by decide⟩ = (⟨56621689,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1027_0_0j0
  · exact n1027_0_0j1
  · exact n1027_0_0j2
  · exact n1027_0_0j3
  · exact n1027_0_0j4
  · exact n1027_0_0j5
  · exact n1027_0_0j6
  · exact n1027_0_0j7
  · exact n1027_0_0j8
  · exact n1027_0_0j9
  · exact n1027_0_0j10
private theorem n1028_0_0j0 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t0
private theorem n1028_0_0j1 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t1
private theorem n1028_0_0j2 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t2
private theorem n1028_0_0j3 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t3
private theorem n1028_0_0j5 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t5
private theorem n1028_0_0j6 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1028_0_0v (fun _ => activeSpan79) n1028_0_0t6
private theorem n1028_0_0j7 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t7
private theorem n1028_0_0j8 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t8
private theorem n1028_0_0j9 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1028_0_0v (by simp) n1028_0_0t9
private theorem n1028_0_0j4 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1028_valid endpointValue1029_valid endpointPass1028_4
private theorem n1028_0_0j10 : SpanFeatureComponent (atomOwner ⟨1028,by decide⟩) 79 (⟨56621689,141557760,by decide,by decide⟩ : ℚ) (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1028_valid endpointValue1029_valid endpointPass1028_10
theorem atomReplay1028 : Numerics.SpanFeatureBounds (atomOwner ⟨1028,by decide⟩) (atomSpan ⟨1028,by decide⟩) (atomLeft ⟨1028,by decide⟩) (atomRight ⟨1028,by decide⟩) := by
  have hs : atomSpan ⟨1028,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1028,by decide⟩ = (⟨56621689,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1028,by decide⟩ = (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1028_0_0j0
  · exact n1028_0_0j1
  · exact n1028_0_0j2
  · exact n1028_0_0j3
  · exact n1028_0_0j4
  · exact n1028_0_0j5
  · exact n1028_0_0j6
  · exact n1028_0_0j7
  · exact n1028_0_0j8
  · exact n1028_0_0j9
  · exact n1028_0_0j10
private theorem n1029_0_0j0 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t0
private theorem n1029_0_0j1 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t1
private theorem n1029_0_0j2 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t2
private theorem n1029_0_0j3 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t3
private theorem n1029_0_0j5 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t5
private theorem n1029_0_0j6 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1029_0_0v (fun _ => activeSpan79) n1029_0_0t6
private theorem n1029_0_0j7 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t7
private theorem n1029_0_0j8 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t8
private theorem n1029_0_0j9 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1029_0_0v (by simp) n1029_0_0t9
private theorem n1029_0_0j4 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1029_valid endpointValue1030_valid endpointPass1029_4
private theorem n1029_0_0j10 : SpanFeatureComponent (atomOwner ⟨1029,by decide⟩) 79 (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) (⟨83884379,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1029_valid endpointValue1030_valid endpointPass1029_10
theorem atomReplay1029 : Numerics.SpanFeatureBounds (atomOwner ⟨1029,by decide⟩) (atomSpan ⟨1029,by decide⟩) (atomLeft ⟨1029,by decide⟩) (atomRight ⟨1029,by decide⟩) := by
  have hs : atomSpan ⟨1029,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1029,by decide⟩ = (⟨18118984267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1029,by decide⟩ = (⟨83884379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1029_0_0j0
  · exact n1029_0_0j1
  · exact n1029_0_0j2
  · exact n1029_0_0j3
  · exact n1029_0_0j4
  · exact n1029_0_0j5
  · exact n1029_0_0j6
  · exact n1029_0_0j7
  · exact n1029_0_0j8
  · exact n1029_0_0j9
  · exact n1029_0_0j10
private theorem n1030_0_0j0 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t0
private theorem n1030_0_0j1 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t1
private theorem n1030_0_0j2 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t2
private theorem n1030_0_0j3 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t3
private theorem n1030_0_0j5 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t5
private theorem n1030_0_0j6 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1030_0_0v (fun _ => activeSpan79) n1030_0_0t6
private theorem n1030_0_0j7 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t7
private theorem n1030_0_0j8 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t8
private theorem n1030_0_0j9 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1030_0_0v (by simp) n1030_0_0t9
private theorem n1030_0_0j4 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1030_valid endpointValue1031_valid endpointPass1030_4
private theorem n1030_0_0j10 : SpanFeatureComponent (atomOwner ⟨1030,by decide⟩) 79 (⟨83884379,209715200,by decide,by decide⟩ : ℚ) (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1030_valid endpointValue1031_valid endpointPass1030_10
theorem atomReplay1030 : Numerics.SpanFeatureBounds (atomOwner ⟨1030,by decide⟩) (atomSpan ⟨1030,by decide⟩) (atomLeft ⟨1030,by decide⟩) (atomRight ⟨1030,by decide⟩) := by
  have hs : atomSpan ⟨1030,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1030,by decide⟩ = (⟨83884379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1030,by decide⟩ = (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1030_0_0j0
  · exact n1030_0_0j1
  · exact n1030_0_0j2
  · exact n1030_0_0j3
  · exact n1030_0_0j4
  · exact n1030_0_0j5
  · exact n1030_0_0j6
  · exact n1030_0_0j7
  · exact n1030_0_0j8
  · exact n1030_0_0j9
  · exact n1030_0_0j10
private theorem n1031_0_0j0 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t0
private theorem n1031_0_0j1 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t1
private theorem n1031_0_0j2 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t2
private theorem n1031_0_0j3 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t3
private theorem n1031_0_0j5 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t5
private theorem n1031_0_0j6 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1031_0_0v (fun _ => activeSpan79) n1031_0_0t6
private theorem n1031_0_0j7 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t7
private theorem n1031_0_0j8 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t8
private theorem n1031_0_0j9 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1031_0_0v (by simp) n1031_0_0t9
private theorem n1031_0_0j4 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1031_valid endpointValue1032_valid endpointPass1031_4
private theorem n1031_0_0j10 : SpanFeatureComponent (atomOwner ⟨1031,by decide⟩) 79 (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) (⟨4423609,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1031_valid endpointValue1032_valid endpointPass1031_10
theorem atomReplay1031 : Numerics.SpanFeatureBounds (atomOwner ⟨1031,by decide⟩) (atomSpan ⟨1031,by decide⟩) (atomLeft ⟨1031,by decide⟩) (atomRight ⟨1031,by decide⟩) := by
  have hs : atomSpan ⟨1031,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1031,by decide⟩ = (⟨3623813053,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1031,by decide⟩ = (⟨4423609,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1031_0_0j0
  · exact n1031_0_0j1
  · exact n1031_0_0j2
  · exact n1031_0_0j3
  · exact n1031_0_0j4
  · exact n1031_0_0j5
  · exact n1031_0_0j6
  · exact n1031_0_0j7
  · exact n1031_0_0j8
  · exact n1031_0_0j9
  · exact n1031_0_0j10
private theorem n1032_0_0j0 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t0
private theorem n1032_0_0j1 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t1
private theorem n1032_0_0j2 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t2
private theorem n1032_0_0j3 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t3
private theorem n1032_0_0j5 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t5
private theorem n1032_0_0j6 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1032_0_0v (fun _ => activeSpan79) n1032_0_0t6
private theorem n1032_0_0j7 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t7
private theorem n1032_0_0j8 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t8
private theorem n1032_0_0j9 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1032_0_0v (by simp) n1032_0_0t9
private theorem n1032_0_0j4 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1032_valid endpointValue1033_valid endpointPass1032_4
private theorem n1032_0_0j10 : SpanFeatureComponent (atomOwner ⟨1032,by decide⟩) 79 (⟨4423609,11059200,by decide,by decide⟩ : ℚ) (⟨134215833,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1032_valid endpointValue1033_valid endpointPass1032_10
theorem atomReplay1032 : Numerics.SpanFeatureBounds (atomOwner ⟨1032,by decide⟩) (atomSpan ⟨1032,by decide⟩) (atomLeft ⟨1032,by decide⟩) (atomRight ⟨1032,by decide⟩) := by
  have hs : atomSpan ⟨1032,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1032,by decide⟩ = (⟨4423609,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1032,by decide⟩ = (⟨134215833,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1032_0_0j0
  · exact n1032_0_0j1
  · exact n1032_0_0j2
  · exact n1032_0_0j3
  · exact n1032_0_0j4
  · exact n1032_0_0j5
  · exact n1032_0_0j6
  · exact n1032_0_0j7
  · exact n1032_0_0j8
  · exact n1032_0_0j9
  · exact n1032_0_0j10
private theorem n1033_0_0j0 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t0
private theorem n1033_0_0j1 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t1
private theorem n1033_0_0j2 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t2
private theorem n1033_0_0j3 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t3
private theorem n1033_0_0j5 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t5
private theorem n1033_0_0j6 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1033_0_0v (fun _ => activeSpan79) n1033_0_0t6
private theorem n1033_0_0j7 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t7
private theorem n1033_0_0j8 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t8
private theorem n1033_0_0j9 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1033_0_0v (by simp) n1033_0_0t9
private theorem n1033_0_0j4 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1033_valid endpointValue1034_valid endpointPass1033_4
private theorem n1033_0_0j10 : SpanFeatureComponent (atomOwner ⟨1033,by decide⟩) 79 (⟨134215833,335544320,by decide,by decide⟩ : ℚ) (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1033_valid endpointValue1034_valid endpointPass1033_10
theorem atomReplay1033 : Numerics.SpanFeatureBounds (atomOwner ⟨1033,by decide⟩) (atomSpan ⟨1033,by decide⟩) (atomLeft ⟨1033,by decide⟩) (atomRight ⟨1033,by decide⟩) := by
  have hs : atomSpan ⟨1033,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1033,by decide⟩ = (⟨134215833,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1033,by decide⟩ = (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1033_0_0j0
  · exact n1033_0_0j1
  · exact n1033_0_0j2
  · exact n1033_0_0j3
  · exact n1033_0_0j4
  · exact n1033_0_0j5
  · exact n1033_0_0j6
  · exact n1033_0_0j7
  · exact n1033_0_0j8
  · exact n1033_0_0j9
  · exact n1033_0_0j10
private theorem n1034_0_0j0 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t0
private theorem n1034_0_0j1 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t1
private theorem n1034_0_0j2 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t2
private theorem n1034_0_0j3 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t3
private theorem n1034_0_0j5 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t5
private theorem n1034_0_0j6 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1034_0_0v (fun _ => activeSpan79) n1034_0_0t6
private theorem n1034_0_0j7 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t7
private theorem n1034_0_0j8 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t8
private theorem n1034_0_0j9 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1034_0_0v (by simp) n1034_0_0t9
private theorem n1034_0_0j4 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1034_valid endpointValue1035_valid endpointPass1034_4
private theorem n1034_0_0j10 : SpanFeatureComponent (atomOwner ⟨1034,by decide⟩) 79 (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1034_valid endpointValue1035_valid endpointPass1034_10
theorem atomReplay1034 : Numerics.SpanFeatureBounds (atomOwner ⟨1034,by decide⟩) (atomSpan ⟨1034,by decide⟩) (atomLeft ⟨1034,by decide⟩) (atomRight ⟨1034,by decide⟩) := by
  have hs : atomSpan ⟨1034,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1034,by decide⟩ = (⟨2264896279,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1034,by decide⟩ = (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1034_0_0j0
  · exact n1034_0_0j1
  · exact n1034_0_0j2
  · exact n1034_0_0j3
  · exact n1034_0_0j4
  · exact n1034_0_0j5
  · exact n1034_0_0j6
  · exact n1034_0_0j7
  · exact n1034_0_0j8
  · exact n1034_0_0j9
  · exact n1034_0_0j10
private theorem n1035_0_0j0 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t0
private theorem n1035_0_0j1 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t1
private theorem n1035_0_0j2 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t2
private theorem n1035_0_0j3 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t3
private theorem n1035_0_0j5 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t5
private theorem n1035_0_0j6 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1035_0_0v (fun _ => activeSpan79) n1035_0_0t6
private theorem n1035_0_0j7 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t7
private theorem n1035_0_0j8 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t8
private theorem n1035_0_0j9 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1035_0_0v (by simp) n1035_0_0t9
private theorem n1035_0_0j4 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1035_valid endpointValue1036_valid endpointPass1035_4
private theorem n1035_0_0j10 : SpanFeatureComponent (atomOwner ⟨1035,by decide⟩) 79 (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) (⟨2097133,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1035_valid endpointValue1036_valid endpointPass1035_10
theorem atomReplay1035 : Numerics.SpanFeatureBounds (atomOwner ⟨1035,by decide⟩) (atomSpan ⟨1035,by decide⟩) (atomLeft ⟨1035,by decide⟩) (atomRight ⟨1035,by decide⟩) := by
  have hs : atomSpan ⟨1035,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1035,by decide⟩ = (⟨18119200789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1035,by decide⟩ = (⟨2097133,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1035_0_0j0
  · exact n1035_0_0j1
  · exact n1035_0_0j2
  · exact n1035_0_0j3
  · exact n1035_0_0j4
  · exact n1035_0_0j5
  · exact n1035_0_0j6
  · exact n1035_0_0j7
  · exact n1035_0_0j8
  · exact n1035_0_0j9
  · exact n1035_0_0j10
private theorem n1036_0_0j0 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t0
private theorem n1036_0_0j1 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t1
private theorem n1036_0_0j2 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t2
private theorem n1036_0_0j3 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t3
private theorem n1036_0_0j5 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t5
private theorem n1036_0_0j6 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1036_0_0v (fun _ => activeSpan79) n1036_0_0t6
private theorem n1036_0_0j7 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t7
private theorem n1036_0_0j8 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t8
private theorem n1036_0_0j9 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1036_0_0v (by simp) n1036_0_0t9
private theorem n1036_0_0j4 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1036_valid endpointValue1037_valid endpointPass1036_4
private theorem n1036_0_0j10 : SpanFeatureComponent (atomOwner ⟨1036,by decide⟩) 79 (⟨2097133,5242880,by decide,by decide⟩ : ℚ) (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1036_valid endpointValue1037_valid endpointPass1036_10
theorem atomReplay1036 : Numerics.SpanFeatureBounds (atomOwner ⟨1036,by decide⟩) (atomSpan ⟨1036,by decide⟩) (atomLeft ⟨1036,by decide⟩) (atomRight ⟨1036,by decide⟩) := by
  have hs : atomSpan ⟨1036,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1036,by decide⟩ = (⟨2097133,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1036,by decide⟩ = (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1036_0_0j0
  · exact n1036_0_0j1
  · exact n1036_0_0j2
  · exact n1036_0_0j3
  · exact n1036_0_0j4
  · exact n1036_0_0j5
  · exact n1036_0_0j6
  · exact n1036_0_0j7
  · exact n1036_0_0j8
  · exact n1036_0_0j9
  · exact n1036_0_0j10
private theorem n1037_0_0j0 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t0
private theorem n1037_0_0j1 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t1
private theorem n1037_0_0j2 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t2
private theorem n1037_0_0j3 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t3
private theorem n1037_0_0j5 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t5
private theorem n1037_0_0j6 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1037_0_0v (fun _ => activeSpan79) n1037_0_0t6
private theorem n1037_0_0j7 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t7
private theorem n1037_0_0j8 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t8
private theorem n1037_0_0j9 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1037_0_0v (by simp) n1037_0_0t9
private theorem n1037_0_0j4 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1037_valid endpointValue1038_valid endpointPass1037_4
private theorem n1037_0_0j10 : SpanFeatureComponent (atomOwner ⟨1037,by decide⟩) 79 (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1037_valid endpointValue1038_valid endpointPass1037_10
theorem atomReplay1037 : Numerics.SpanFeatureBounds (atomOwner ⟨1037,by decide⟩) (atomSpan ⟨1037,by decide⟩) (atomLeft ⟨1037,by decide⟩) (atomRight ⟨1037,by decide⟩) := by
  have hs : atomSpan ⟨1037,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1037,by decide⟩ = (⟨18119255219,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1037,by decide⟩ = (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1037_0_0j0
  · exact n1037_0_0j1
  · exact n1037_0_0j2
  · exact n1037_0_0j3
  · exact n1037_0_0j4
  · exact n1037_0_0j5
  · exact n1037_0_0j6
  · exact n1037_0_0j7
  · exact n1037_0_0j8
  · exact n1037_0_0j9
  · exact n1037_0_0j10
private theorem n1038_0_0j0 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t0
private theorem n1038_0_0j1 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t1
private theorem n1038_0_0j2 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t2
private theorem n1038_0_0j3 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t3
private theorem n1038_0_0j5 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t5
private theorem n1038_0_0j6 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1038_0_0v (fun _ => activeSpan79) n1038_0_0t6
private theorem n1038_0_0j7 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t7
private theorem n1038_0_0j8 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t8
private theorem n1038_0_0j9 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1038_0_0v (by simp) n1038_0_0t9
private theorem n1038_0_0j4 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1038_valid endpointValue1039_valid endpointPass1038_4
private theorem n1038_0_0j10 : SpanFeatureComponent (atomOwner ⟨1038,by decide⟩) 79 (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1038_valid endpointValue1039_valid endpointPass1038_10
theorem atomReplay1038 : Numerics.SpanFeatureBounds (atomOwner ⟨1038,by decide⟩) (atomSpan ⟨1038,by decide⟩) (atomLeft ⟨1038,by decide⟩) (atomRight ⟨1038,by decide⟩) := by
  have hs : atomSpan ⟨1038,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1038,by decide⟩ = (⟨452981977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1038,by decide⟩ = (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1038_0_0j0
  · exact n1038_0_0j1
  · exact n1038_0_0j2
  · exact n1038_0_0j3
  · exact n1038_0_0j4
  · exact n1038_0_0j5
  · exact n1038_0_0j6
  · exact n1038_0_0j7
  · exact n1038_0_0j8
  · exact n1038_0_0j9
  · exact n1038_0_0j10
private theorem n1039_0_0j0 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t0
private theorem n1039_0_0j1 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t1
private theorem n1039_0_0j2 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t2
private theorem n1039_0_0j3 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t3
private theorem n1039_0_0j5 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t5
private theorem n1039_0_0j6 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1039_0_0v (fun _ => activeSpan79) n1039_0_0t6
private theorem n1039_0_0j7 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t7
private theorem n1039_0_0j8 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t8
private theorem n1039_0_0j9 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1039_0_0v (by simp) n1039_0_0t9
private theorem n1039_0_0j4 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1039_valid endpointValue1040_valid endpointPass1039_4
private theorem n1039_0_0j10 : SpanFeatureComponent (atomOwner ⟨1039,by decide⟩) 79 (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) (⟨35389297,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1039_valid endpointValue1040_valid endpointPass1039_10
theorem atomReplay1039 : Numerics.SpanFeatureBounds (atomOwner ⟨1039,by decide⟩) (atomSpan ⟨1039,by decide⟩) (atomLeft ⟨1039,by decide⟩) (atomRight ⟨1039,by decide⟩) := by
  have hs : atomSpan ⟨1039,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1039,by decide⟩ = (⟨671085211,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1039,by decide⟩ = (⟨35389297,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1039_0_0j0
  · exact n1039_0_0j1
  · exact n1039_0_0j2
  · exact n1039_0_0j3
  · exact n1039_0_0j4
  · exact n1039_0_0j5
  · exact n1039_0_0j6
  · exact n1039_0_0j7
  · exact n1039_0_0j8
  · exact n1039_0_0j9
  · exact n1039_0_0j10
private theorem n1040_0_0j0 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t0
private theorem n1040_0_0j1 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t1
private theorem n1040_0_0j2 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t2
private theorem n1040_0_0j3 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t3
private theorem n1040_0_0j5 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t5
private theorem n1040_0_0j6 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1040_0_0v (fun _ => activeSpan79) n1040_0_0t6
private theorem n1040_0_0j7 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t7
private theorem n1040_0_0j8 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t8
private theorem n1040_0_0j9 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1040_0_0v (by simp) n1040_0_0t9
private theorem n1040_0_0j4 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1040_valid endpointValue1041_valid endpointPass1040_4
private theorem n1040_0_0j10 : SpanFeatureComponent (atomOwner ⟨1040,by decide⟩) 79 (⟨35389297,88473600,by decide,by decide⟩ : ℚ) (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1040_valid endpointValue1041_valid endpointPass1040_10
theorem atomReplay1040 : Numerics.SpanFeatureBounds (atomOwner ⟨1040,by decide⟩) (atomSpan ⟨1040,by decide⟩) (atomLeft ⟨1040,by decide⟩) (atomRight ⟨1040,by decide⟩) := by
  have hs : atomSpan ⟨1040,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1040,by decide⟩ = (⟨35389297,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1040,by decide⟩ = (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1040_0_0j0
  · exact n1040_0_0j1
  · exact n1040_0_0j2
  · exact n1040_0_0j3
  · exact n1040_0_0j4
  · exact n1040_0_0j5
  · exact n1040_0_0j6
  · exact n1040_0_0j7
  · exact n1040_0_0j8
  · exact n1040_0_0j9
  · exact n1040_0_0j10
private theorem n1041_0_0j0 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t0
private theorem n1041_0_0j1 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t1
private theorem n1041_0_0j2 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t2
private theorem n1041_0_0j3 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t3
private theorem n1041_0_0j5 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t5
private theorem n1041_0_0j6 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1041_0_0v (fun _ => activeSpan79) n1041_0_0t6
private theorem n1041_0_0j7 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t7
private theorem n1041_0_0j8 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t8
private theorem n1041_0_0j9 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1041_0_0v (by simp) n1041_0_0t9
private theorem n1041_0_0j4 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1041_valid endpointValue1042_valid endpointPass1041_4
private theorem n1041_0_0j10 : SpanFeatureComponent (atomOwner ⟨1041,by decide⟩) 79 (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) (⟨83885889,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1041_valid endpointValue1042_valid endpointPass1041_10
theorem atomReplay1041 : Numerics.SpanFeatureBounds (atomOwner ⟨1041,by decide⟩) (atomSpan ⟨1041,by decide⟩) (atomLeft ⟨1041,by decide⟩) (atomRight ⟨1041,by decide⟩) := by
  have hs : atomSpan ⟨1041,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1041,by decide⟩ = (⟨724773487,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1041,by decide⟩ = (⟨83885889,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1041_0_0j0
  · exact n1041_0_0j1
  · exact n1041_0_0j2
  · exact n1041_0_0j3
  · exact n1041_0_0j4
  · exact n1041_0_0j5
  · exact n1041_0_0j6
  · exact n1041_0_0j7
  · exact n1041_0_0j8
  · exact n1041_0_0j9
  · exact n1041_0_0j10
private theorem n1042_0_0j0 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t0
private theorem n1042_0_0j1 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t1
private theorem n1042_0_0j2 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t2
private theorem n1042_0_0j3 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t3
private theorem n1042_0_0j5 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t5
private theorem n1042_0_0j6 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1042_0_0v (fun _ => activeSpan79) n1042_0_0t6
private theorem n1042_0_0j7 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t7
private theorem n1042_0_0j8 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t8
private theorem n1042_0_0j9 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1042_0_0v (by simp) n1042_0_0t9
private theorem n1042_0_0j4 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1042_valid endpointValue1043_valid endpointPass1042_4
private theorem n1042_0_0j10 : SpanFeatureComponent (atomOwner ⟨1042,by decide⟩) 79 (⟨83885889,209715200,by decide,by decide⟩ : ℚ) (⟨283115233,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1042_valid endpointValue1043_valid endpointPass1042_10
theorem atomReplay1042 : Numerics.SpanFeatureBounds (atomOwner ⟨1042,by decide⟩) (atomSpan ⟨1042,by decide⟩) (atomLeft ⟨1042,by decide⟩) (atomRight ⟨1042,by decide⟩) := by
  have hs : atomSpan ⟨1042,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1042,by decide⟩ = (⟨83885889,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1042,by decide⟩ = (⟨283115233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1042_0_0j0
  · exact n1042_0_0j1
  · exact n1042_0_0j2
  · exact n1042_0_0j3
  · exact n1042_0_0j4
  · exact n1042_0_0j5
  · exact n1042_0_0j6
  · exact n1042_0_0j7
  · exact n1042_0_0j8
  · exact n1042_0_0j9
  · exact n1042_0_0j10
private theorem n1043_0_0j0 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t0
private theorem n1043_0_0j1 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t1
private theorem n1043_0_0j2 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t2
private theorem n1043_0_0j3 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t3
private theorem n1043_0_0j5 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t5
private theorem n1043_0_0j6 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1043_0_0v (fun _ => activeSpan79) n1043_0_0t6
private theorem n1043_0_0j7 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t7
private theorem n1043_0_0j8 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t8
private theorem n1043_0_0j9 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1043_0_0v (by simp) n1043_0_0t9
private theorem n1043_0_0j4 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1043_valid endpointValue1044_valid endpointPass1043_4
private theorem n1043_0_0j10 : SpanFeatureComponent (atomOwner ⟨1043,by decide⟩) 79 (⟨283115233,707788800,by decide,by decide⟩ : ℚ) (⟨2,5,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1043_valid endpointValue1044_valid endpointPass1043_10
theorem atomReplay1043 : Numerics.SpanFeatureBounds (atomOwner ⟨1043,by decide⟩) (atomSpan ⟨1043,by decide⟩) (atomLeft ⟨1043,by decide⟩) (atomRight ⟨1043,by decide⟩) := by
  have hs : atomSpan ⟨1043,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1043,by decide⟩ = (⟨283115233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1043,by decide⟩ = (⟨2,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1043_0_0j0
  · exact n1043_0_0j1
  · exact n1043_0_0j2
  · exact n1043_0_0j3
  · exact n1043_0_0j4
  · exact n1043_0_0j5
  · exact n1043_0_0j6
  · exact n1043_0_0j7
  · exact n1043_0_0j8
  · exact n1043_0_0j9
  · exact n1043_0_0j10
private theorem n1044_0_0j0 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_0_0v (by simp) n1044_0_0t0
private theorem n1044_0_0j1 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_0_0v (by simp) n1044_0_0t1
private theorem n1044_0_0j2 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_0_0v (by simp) n1044_0_0t2
private theorem n1044_0_0j3 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_0_0v (by simp) n1044_0_0t3
private theorem n1044_0_0j5 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_0_0v (by simp) n1044_0_0t5
private theorem n1044_0_0j9 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_0_0v (by simp) n1044_0_0t9
private theorem n1044_3_0j6 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes80) n1044_3_0v (fun _ => activeSpan80) n1044_3_0t6
private theorem n1044_7_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_0v (by simp) n1044_7_0t8
private theorem n1044_9_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨18119394431,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_0v (by simp) n1044_9_0t7
private theorem n1044_9_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨18119394431,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_0v (by simp) n1044_9_0t10
private theorem n1044_9_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119394431,45298483200,by decide,by decide⟩ : ℚ) (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_1v (by simp) n1044_9_1t10
private theorem n1044_10_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119394431,45298483200,by decide,by decide⟩ : ℚ) (⟨452984947,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_2v (by simp) n1044_10_2t7
private theorem n1044_10_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨452984947,1132462080,by decide,by decide⟩ : ℚ) (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_3v (by simp) n1044_10_3t7
private theorem n1044_9_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119394431,45298483200,by decide,by decide⟩ : ℚ) (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_2j7 n1044_10_3j7
private theorem n1044_8_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_0j7 n1044_9_1j7
private theorem n1044_8_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_9_0j10 n1044_9_1j10
private theorem n1044_9_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) (⟨283115807,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_2v (by simp) n1044_9_2t7
private theorem n1044_9_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) (⟨283115807,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_2v (by simp) n1044_9_2t10
private theorem n1044_10_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨283115807,707788800,by decide,by decide⟩ : ℚ) (⟨3623884391,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_6v (by simp) n1044_10_6t7
private theorem n1044_10_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨283115807,707788800,by decide,by decide⟩ : ℚ) (⟨3623884391,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_6v (by simp) n1044_10_6t10
private theorem n1044_10_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3623884391,9059696640,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_7v (by simp) n1044_10_7t7
private theorem n1044_10_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3623884391,9059696640,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_7v (by simp) n1044_10_7t10
private theorem n1044_9_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨283115807,707788800,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_6j7 n1044_10_7j7
private theorem n1044_9_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨283115807,707788800,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_10_6j10 n1044_10_7j10
private theorem n1044_8_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_2j7 n1044_9_3j7
private theorem n1044_8_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671089023,1677721600,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_9_2j10 n1044_9_3j10
private theorem n1044_7_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_0j7 n1044_8_1j7
private theorem n1044_7_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨83886271,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_8_0j10 n1044_8_1j10
private theorem n1044_8_2j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_2v (by simp) n1044_8_2t8
private theorem n1044_9_4j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨3623889877,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_4v (by simp) n1044_9_4t7
private theorem n1044_9_4j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨3623889877,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_4v (by simp) n1044_9_4t10
private theorem n1044_10_10j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3623889877,9059696640,by decide,by decide⟩ : ℚ) (⟨35389583,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_10v (by simp) n1044_10_10t7
private theorem n1044_10_10j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3623889877,9059696640,by decide,by decide⟩ : ℚ) (⟨35389583,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_10v (by simp) n1044_10_10t10
private theorem n1044_10_11j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨35389583,88473600,by decide,by decide⟩ : ℚ) (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_11v (by simp) n1044_10_11t7
private theorem n1044_10_11j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨35389583,88473600,by decide,by decide⟩ : ℚ) (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_11v (by simp) n1044_10_11t10
private theorem n1044_9_5j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3623889877,9059696640,by decide,by decide⟩ : ℚ) (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_10j7 n1044_10_11j7
private theorem n1044_9_5j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3623889877,9059696640,by decide,by decide⟩ : ℚ) (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_10_10j10 n1044_10_11j10
private theorem n1044_8_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_4j7 n1044_9_5j7
private theorem n1044_8_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_9_4j10 n1044_9_5j10
private theorem n1044_9_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_6v (by simp) n1044_9_6t7
private theorem n1044_9_6j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_6v (by simp) n1044_9_6t8
private theorem n1044_9_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_6v (by simp) n1044_9_6t10
private theorem n1044_9_7j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_7v (by simp) n1044_9_7t8
private theorem n1044_10_14j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) (⟨18119531341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_14v (by simp) n1044_10_14t7
private theorem n1044_10_14j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) (⟨18119531341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_14v (by simp) n1044_10_14t10
private theorem n1044_10_15j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119531341,45298483200,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_15v (by simp) n1044_10_15t7
private theorem n1044_10_15j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119531341,45298483200,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_15v (by simp) n1044_10_15t10
private theorem n1044_9_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_14j7 n1044_10_15j7
private theorem n1044_9_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨452987687,1132462080,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_10_14j10 n1044_10_15j10
private theorem n1044_8_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_6j7 n1044_9_7j7
private theorem n1044_8_3j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_9_6j8 n1044_9_7j8
private theorem n1044_8_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671092069,1677721600,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_9_6j10 n1044_9_7j10
private theorem n1044_7_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_2j7 n1044_8_3j7
private theorem n1044_7_1j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_2j8 n1044_8_3j8
private theorem n1044_7_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83886271,209715200,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_8_2j10 n1044_8_3j10
private theorem n1044_6_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_0j7 n1044_7_1j7
private theorem n1044_6_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_0j8 n1044_7_1j8
private theorem n1044_6_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨2097171,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_7_0j10 n1044_7_1j10
private theorem n1044_9_8j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨18119585771,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_8v (by simp) n1044_9_8t7
private theorem n1044_9_8j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨18119585771,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_8v (by simp) n1044_9_8t8
private theorem n1044_9_8j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨18119585771,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_8v (by simp) n1044_9_8t10
private theorem n1044_9_9j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119585771,45298483200,by decide,by decide⟩ : ℚ) (⟨134219623,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_9v (by simp) n1044_9_9t8
private theorem n1044_9_9j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119585771,45298483200,by decide,by decide⟩ : ℚ) (⟨134219623,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_9v (by simp) n1044_9_9t10
private theorem n1044_10_18j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119585771,45298483200,by decide,by decide⟩ : ℚ) (⟨2264952041,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_18v (by simp) n1044_10_18t7
private theorem n1044_10_19j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2264952041,5662310400,by decide,by decide⟩ : ℚ) (⟨134219623,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_19v (by simp) n1044_10_19t7
private theorem n1044_9_9j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119585771,45298483200,by decide,by decide⟩ : ℚ) (⟨134219623,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_18j7 n1044_10_19j7
private theorem n1044_8_4j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨134219623,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_8j7 n1044_9_9j7
private theorem n1044_8_4j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨134219623,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_9_8j8 n1044_9_9j8
private theorem n1044_8_4j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨134219623,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_9_8j10 n1044_9_9j10
private theorem n1044_9_10j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134219623,335544320,by decide,by decide⟩ : ℚ) (⟨4423751,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_10v (by simp) n1044_9_10t7
private theorem n1044_9_10j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134219623,335544320,by decide,by decide⟩ : ℚ) (⟨4423751,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_10v (by simp) n1044_9_10t8
private theorem n1044_9_10j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134219623,335544320,by decide,by decide⟩ : ℚ) (⟨4423751,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_10v (by simp) n1044_9_10t10
private theorem n1044_9_11j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4423751,11059200,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_11v (by simp) n1044_9_11t8
private theorem n1044_9_11j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4423751,11059200,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_11v (by simp) n1044_9_11t10
private theorem n1044_10_22j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4423751,11059200,by decide,by decide⟩ : ℚ) (⟨3623944259,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_22v (by simp) n1044_10_22t7
private theorem n1044_10_23j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3623944259,9059696640,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_23v (by simp) n1044_10_23t7
private theorem n1044_9_11j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4423751,11059200,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_22j7 n1044_10_23j7
private theorem n1044_8_5j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134219623,335544320,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_10j7 n1044_9_11j7
private theorem n1044_8_5j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134219623,335544320,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_9_10j8 n1044_9_11j8
private theorem n1044_8_5j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134219623,335544320,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_9_10j10 n1044_9_11j10
private theorem n1044_7_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_4j7 n1044_8_5j7
private theorem n1044_7_2j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_4j8 n1044_8_5j8
private theorem n1044_7_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨83887781,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_8_4j10 n1044_8_5j10
private theorem n1044_9_12j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨18119802293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_12v (by simp) n1044_9_12t7
private theorem n1044_9_12j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨18119802293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_12v (by simp) n1044_9_12t8
private theorem n1044_9_12j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨18119802293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_12v (by simp) n1044_9_12t10
private theorem n1044_9_13j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119802293,45298483200,by decide,by decide⟩ : ℚ) (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_13v (by simp) n1044_9_13t8
private theorem n1044_9_13j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119802293,45298483200,by decide,by decide⟩ : ℚ) (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_13v (by simp) n1044_9_13t10
private theorem n1044_10_26j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119802293,45298483200,by decide,by decide⟩ : ℚ) (⟨56624519,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_26v (by simp) n1044_10_26t7
private theorem n1044_10_27j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨56624519,141557760,by decide,by decide⟩ : ℚ) (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_27v (by simp) n1044_10_27t7
private theorem n1044_9_13j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119802293,45298483200,by decide,by decide⟩ : ℚ) (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_26j7 n1044_10_27j7
private theorem n1044_8_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_12j7 n1044_9_13j7
private theorem n1044_8_6j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_9_12j8 n1044_9_13j8
private theorem n1044_8_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_9_12j10 n1044_9_13j10
private theorem n1044_8_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_7v (by simp) n1044_8_7t10
private theorem n1044_9_14j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) (⟨90599701,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_14v (by simp) n1044_9_14t7
private theorem n1044_9_14j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) (⟨90599701,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_14v (by simp) n1044_9_14t8
private theorem n1044_9_15j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨90599701,226492416,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_15v (by simp) n1044_9_15t8
private theorem n1044_10_30j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨90599701,226492416,by decide,by decide⟩ : ℚ) (⟨18119990521,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_30v (by simp) n1044_10_30t7
private theorem n1044_10_31j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18119990521,45298483200,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_10_31v (by simp) n1044_10_31t7
private theorem n1044_9_15j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨90599701,226492416,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_10_30j7 n1044_10_31j7
private theorem n1044_8_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_14j7 n1044_9_15j7
private theorem n1044_8_7j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671107113,1677721600,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_9_14j8 n1044_9_15j8
private theorem n1044_7_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_6j7 n1044_8_7j7
private theorem n1044_7_3j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_6j8 n1044_8_7j8
private theorem n1044_7_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83887781,209715200,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_8_6j10 n1044_8_7j10
private theorem n1044_6_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_2j7 n1044_7_3j7
private theorem n1044_6_1j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_2j8 n1044_7_3j8
private theorem n1044_6_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097171,5242880,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_7_2j10 n1044_7_3j10
private theorem n1044_5_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_0j7 n1044_6_1j7
private theorem n1044_5_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_0j8 n1044_6_1j8
private theorem n1044_5_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨1310767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_6_0j10 n1044_6_1j10
private theorem n1044_8_8j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨134223803,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_8v (by simp) n1044_8_8t10
private theorem n1044_9_16j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨3624019531,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_16v (by simp) n1044_9_16t7
private theorem n1044_9_16j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨3624019531,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_16v (by simp) n1044_9_16t8
private theorem n1044_9_17j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3624019531,9059696640,by decide,by decide⟩ : ℚ) (⟨134223803,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_17v (by simp) n1044_9_17t7
private theorem n1044_9_17j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨3624019531,9059696640,by decide,by decide⟩ : ℚ) (⟨134223803,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_17v (by simp) n1044_9_17t8
private theorem n1044_8_8j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨134223803,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_16j7 n1044_9_17j7
private theorem n1044_8_8j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨134223803,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_9_16j8 n1044_9_17j8
private theorem n1044_8_9j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134223803,335544320,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_9v (by simp) n1044_8_9t10
private theorem n1044_9_18j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134223803,335544320,by decide,by decide⟩ : ℚ) (⟨283129289,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_18v (by simp) n1044_9_18t7
private theorem n1044_9_18j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134223803,335544320,by decide,by decide⟩ : ℚ) (⟨283129289,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_18v (by simp) n1044_9_18t8
private theorem n1044_9_19j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨283129289,707788800,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_19v (by simp) n1044_9_19t7
private theorem n1044_9_19j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨283129289,707788800,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_19v (by simp) n1044_9_19t8
private theorem n1044_8_9j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134223803,335544320,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_18j7 n1044_9_19j7
private theorem n1044_8_9j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134223803,335544320,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_9_18j8 n1044_9_19j8
private theorem n1044_7_4j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_8j7 n1044_8_9j7
private theorem n1044_7_4j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_8j8 n1044_8_9j8
private theorem n1044_7_4j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨16778151,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_8_8j10 n1044_8_9j10
private theorem n1044_8_10j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16778151,41943040,by decide,by decide⟩ : ℚ) (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_10v (by simp) n1044_8_10t8
private theorem n1044_8_10j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16778151,41943040,by decide,by decide⟩ : ℚ) (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_10v (by simp) n1044_8_10t10
private theorem n1044_9_20j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16778151,41943040,by decide,by decide⟩ : ℚ) (⟨18120470561,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_20v (by simp) n1044_9_20t7
private theorem n1044_9_21j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨18120470561,45298483200,by decide,by decide⟩ : ℚ) (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_21v (by simp) n1044_9_21t7
private theorem n1044_8_10j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16778151,41943040,by decide,by decide⟩ : ℚ) (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_20j7 n1044_9_21j7
private theorem n1044_8_11j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_11v (by simp) n1044_8_11t8
private theorem n1044_8_11j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_11v (by simp) n1044_8_11t10
private theorem n1044_9_22j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) (⟨2265085711,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_22v (by simp) n1044_9_22t7
private theorem n1044_9_23j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2265085711,5662310400,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_9_23v (by simp) n1044_9_23t7
private theorem n1044_8_11j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671133773,1677721600,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_9_22j7 n1044_9_23j7
private theorem n1044_7_5j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16778151,41943040,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_10j7 n1044_8_11j7
private theorem n1044_7_5j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16778151,41943040,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_10j8 n1044_8_11j8
private theorem n1044_7_5j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16778151,41943040,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_8_10j10 n1044_8_11j10
private theorem n1044_6_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_4j7 n1044_7_5j7
private theorem n1044_6_2j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_4j8 n1044_7_5j8
private theorem n1044_6_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨10486597,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_7_4j10 n1044_7_5j10
private theorem n1044_8_12j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨671151339,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_12v (by simp) n1044_8_12t7
private theorem n1044_8_12j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨671151339,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_12v (by simp) n1044_8_12t8
private theorem n1044_8_12j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨671151339,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_12v (by simp) n1044_8_12t10
private theorem n1044_8_13j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671151339,1677721600,by decide,by decide⟩ : ℚ) (⟨16779029,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_13v (by simp) n1044_8_13t7
private theorem n1044_8_13j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671151339,1677721600,by decide,by decide⟩ : ℚ) (⟨16779029,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_13v (by simp) n1044_8_13t8
private theorem n1044_8_13j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671151339,1677721600,by decide,by decide⟩ : ℚ) (⟨16779029,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_13v (by simp) n1044_8_13t10
private theorem n1044_7_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨16779029,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_12j7 n1044_8_13j7
private theorem n1044_7_6j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨16779029,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_12j8 n1044_8_13j8
private theorem n1044_7_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨16779029,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_8_12j10 n1044_8_13j10
private theorem n1044_7_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16779029,41943040,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_7v (by simp) n1044_7_7t10
private theorem n1044_8_14j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16779029,41943040,by decide,by decide⟩ : ℚ) (⟨134234333,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_14v (by simp) n1044_8_14t7
private theorem n1044_8_14j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16779029,41943040,by decide,by decide⟩ : ℚ) (⟨134234333,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_14v (by simp) n1044_8_14t8
private theorem n1044_8_15j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134234333,335544320,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_15v (by simp) n1044_8_15t7
private theorem n1044_8_15j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134234333,335544320,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_15v (by simp) n1044_8_15t8
private theorem n1044_7_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16779029,41943040,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_14j7 n1044_8_15j7
private theorem n1044_7_7j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16779029,41943040,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_14j8 n1044_8_15j8
private theorem n1044_6_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_6j7 n1044_7_7j7
private theorem n1044_6_3j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_6j8 n1044_7_7j8
private theorem n1044_6_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10486597,26214400,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_7_6j10 n1044_7_7j10
private theorem n1044_5_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_2j7 n1044_6_3j7
private theorem n1044_5_1j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_2j8 n1044_6_3j8
private theorem n1044_5_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1310767,3276800,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_6_2j10 n1044_6_3j10
private theorem n1044_4_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_0j7 n1044_5_1j7
private theorem n1044_4_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_0j8 n1044_5_1j8
private theorem n1044_4_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨163863,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_5_0j10 n1044_5_1j10
private theorem n1044_7_8j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨83900903,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_8v (by simp) n1044_7_8t10
private theorem n1044_8_16j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨671194703,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_16v (by simp) n1044_8_16t7
private theorem n1044_8_16j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨671194703,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_16v (by simp) n1044_8_16t8
private theorem n1044_8_17j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671194703,1677721600,by decide,by decide⟩ : ℚ) (⟨83900903,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_17v (by simp) n1044_8_17t7
private theorem n1044_8_17j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671194703,1677721600,by decide,by decide⟩ : ℚ) (⟨83900903,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_17v (by simp) n1044_8_17t8
private theorem n1044_7_8j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨83900903,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_16j7 n1044_8_17j7
private theorem n1044_7_8j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨83900903,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_16j8 n1044_8_17j8
private theorem n1044_7_9j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83900903,209715200,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_9v (by simp) n1044_7_9t10
private theorem n1044_8_18j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83900903,209715200,by decide,by decide⟩ : ℚ) (⟨134244081,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_18v (by simp) n1044_8_18t7
private theorem n1044_8_18j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83900903,209715200,by decide,by decide⟩ : ℚ) (⟨134244081,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_18v (by simp) n1044_8_18t8
private theorem n1044_8_19j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134244081,335544320,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_19v (by simp) n1044_8_19t7
private theorem n1044_8_19j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨134244081,335544320,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_19v (by simp) n1044_8_19t8
private theorem n1044_7_9j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83900903,209715200,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_18j7 n1044_8_19j7
private theorem n1044_7_9j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83900903,209715200,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_18j8 n1044_8_19j8
private theorem n1044_6_4j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_8j7 n1044_7_9j7
private theorem n1044_6_4j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_8j8 n1044_7_9j8
private theorem n1044_6_4j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨2097607,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_7_8j10 n1044_7_9j10
private theorem n1044_7_10j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨83907981,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_10v (by simp) n1044_7_10t10
private theorem n1044_8_20j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨671248723,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_20v (by simp) n1044_8_20t7
private theorem n1044_8_20j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨671248723,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_20v (by simp) n1044_8_20t8
private theorem n1044_8_21j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671248723,1677721600,by decide,by decide⟩ : ℚ) (⟨83907981,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_21v (by simp) n1044_8_21t7
private theorem n1044_8_21j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671248723,1677721600,by decide,by decide⟩ : ℚ) (⟨83907981,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_21v (by simp) n1044_8_21t8
private theorem n1044_7_10j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨83907981,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_20j7 n1044_8_21j7
private theorem n1044_7_10j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨83907981,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_20j8 n1044_8_21j8
private theorem n1044_7_11j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83907981,209715200,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_11v (by simp) n1044_7_11t10
private theorem n1044_8_22j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83907981,209715200,by decide,by decide⟩ : ℚ) (⟨671279609,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_22v (by simp) n1044_8_22t7
private theorem n1044_8_22j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83907981,209715200,by decide,by decide⟩ : ℚ) (⟨671279609,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_22v (by simp) n1044_8_22t8
private theorem n1044_8_23j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671279609,1677721600,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_23v (by simp) n1044_8_23t7
private theorem n1044_8_23j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨671279609,1677721600,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_8_23v (by simp) n1044_8_23t8
private theorem n1044_7_11j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83907981,209715200,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_8_22j7 n1044_8_23j7
private theorem n1044_7_11j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83907981,209715200,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_8_22j8 n1044_8_23j8
private theorem n1044_6_5j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_10j7 n1044_7_11j7
private theorem n1044_6_5j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_10j8 n1044_7_11j8
private theorem n1044_6_5j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2097607,5242880,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_7_10j10 n1044_7_11j10
private theorem n1044_5_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_4j7 n1044_6_5j7
private theorem n1044_5_2j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_4j8 n1044_6_5j8
private theorem n1044_5_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨52445,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_6_4j10 n1044_6_5j10
private theorem n1044_7_12j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨83916331,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_12v (by simp) n1044_7_12t7
private theorem n1044_7_12j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨83916331,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_12v (by simp) n1044_7_12t8
private theorem n1044_7_12j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨83916331,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_12v (by simp) n1044_7_12t10
private theorem n1044_7_13j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83916331,209715200,by decide,by decide⟩ : ℚ) (⟨10490121,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_13v (by simp) n1044_7_13t7
private theorem n1044_7_13j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83916331,209715200,by decide,by decide⟩ : ℚ) (⟨10490121,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_13v (by simp) n1044_7_13t8
private theorem n1044_7_13j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83916331,209715200,by decide,by decide⟩ : ℚ) (⟨10490121,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_13v (by simp) n1044_7_13t10
private theorem n1044_6_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨10490121,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_12j7 n1044_7_13j7
private theorem n1044_6_6j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨10490121,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_12j8 n1044_7_13j8
private theorem n1044_6_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨10490121,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_7_12j10 n1044_7_13j10
private theorem n1044_6_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10490121,26214400,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_7v (by simp) n1044_6_7t10
private theorem n1044_7_14j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10490121,26214400,by decide,by decide⟩ : ℚ) (⟨16785181,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_14v (by simp) n1044_7_14t7
private theorem n1044_7_14j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10490121,26214400,by decide,by decide⟩ : ℚ) (⟨16785181,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_14v (by simp) n1044_7_14t8
private theorem n1044_7_15j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16785181,41943040,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_15v (by simp) n1044_7_15t7
private theorem n1044_7_15j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16785181,41943040,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_15v (by simp) n1044_7_15t8
private theorem n1044_6_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10490121,26214400,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_14j7 n1044_7_15j7
private theorem n1044_6_7j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10490121,26214400,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_14j8 n1044_7_15j8
private theorem n1044_5_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_6j7 n1044_6_7j7
private theorem n1044_5_3j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_6j8 n1044_6_7j8
private theorem n1044_5_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨52445,131072,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_6_6j10 n1044_6_7j10
private theorem n1044_4_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_2j7 n1044_5_3j7
private theorem n1044_4_1j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_2j8 n1044_5_3j8
private theorem n1044_4_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨163863,409600,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_5_2j10 n1044_5_3j10
private theorem n1044_3_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_4_0j7 n1044_4_1j7
private theorem n1044_3_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_4_0j8 n1044_4_1j8
private theorem n1044_3_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨20491,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_4_0j10 n1044_4_1j10
private theorem n1044_3_1j6 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes80) n1044_3_1v (fun _ => activeSpan80) n1044_3_1t6
private theorem n1044_6_8j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨10492807,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_8v (by simp) n1044_6_8t10
private theorem n1044_7_16j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨16787331,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_16v (by simp) n1044_7_16t7
private theorem n1044_7_16j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨16787331,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_16v (by simp) n1044_7_16t8
private theorem n1044_7_17j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16787331,41943040,by decide,by decide⟩ : ℚ) (⟨10492807,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_17v (by simp) n1044_7_17t7
private theorem n1044_7_17j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨16787331,41943040,by decide,by decide⟩ : ℚ) (⟨10492807,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_17v (by simp) n1044_7_17t8
private theorem n1044_6_8j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨10492807,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_16j7 n1044_7_17j7
private theorem n1044_6_8j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨10492807,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_16j8 n1044_7_17j8
private theorem n1044_6_9j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10492807,26214400,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_9v (by simp) n1044_6_9t10
private theorem n1044_7_18j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10492807,26214400,by decide,by decide⟩ : ℚ) (⟨83948533,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_18v (by simp) n1044_7_18t7
private theorem n1044_7_18j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10492807,26214400,by decide,by decide⟩ : ℚ) (⟨83948533,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_18v (by simp) n1044_7_18t8
private theorem n1044_7_19j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83948533,209715200,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_19v (by simp) n1044_7_19t7
private theorem n1044_7_19j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83948533,209715200,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_19v (by simp) n1044_7_19t8
private theorem n1044_6_9j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10492807,26214400,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_18j7 n1044_7_19j7
private theorem n1044_6_9j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10492807,26214400,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_18j8 n1044_7_19j8
private theorem n1044_5_4j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_8j7 n1044_6_9j7
private theorem n1044_5_4j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_8j8 n1044_6_9j8
private theorem n1044_5_4j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨262359,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_6_8j10 n1044_6_9j10
private theorem n1044_6_10j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨2099209,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_10v (by simp) n1044_6_10t10
private theorem n1044_7_20j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨83961491,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_20v (by simp) n1044_7_20t7
private theorem n1044_7_20j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨83961491,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_20v (by simp) n1044_7_20t8
private theorem n1044_7_21j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83961491,209715200,by decide,by decide⟩ : ℚ) (⟨2099209,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_21v (by simp) n1044_7_21t7
private theorem n1044_7_21j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83961491,209715200,by decide,by decide⟩ : ℚ) (⟨2099209,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_21v (by simp) n1044_7_21t8
private theorem n1044_6_10j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨2099209,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_20j7 n1044_7_21j7
private theorem n1044_6_10j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨2099209,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_20j8 n1044_7_21j8
private theorem n1044_6_11j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2099209,5242880,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_11v (by simp) n1044_6_11t10
private theorem n1044_7_22j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2099209,5242880,by decide,by decide⟩ : ℚ) (⟨83975481,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_22v (by simp) n1044_7_22t7
private theorem n1044_7_22j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2099209,5242880,by decide,by decide⟩ : ℚ) (⟨83975481,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_22v (by simp) n1044_7_22t8
private theorem n1044_7_23j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83975481,209715200,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_23v (by simp) n1044_7_23t7
private theorem n1044_7_23j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨83975481,209715200,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_7_23v (by simp) n1044_7_23t8
private theorem n1044_6_11j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2099209,5242880,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_7_22j7 n1044_7_23j7
private theorem n1044_6_11j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2099209,5242880,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_7_22j8 n1044_7_23j8
private theorem n1044_5_5j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_10j7 n1044_6_11j7
private theorem n1044_5_5j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_10j8 n1044_6_11j8
private theorem n1044_5_5j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨262359,655360,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_6_10j10 n1044_6_11j10
private theorem n1044_4_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_4j7 n1044_5_5j7
private theorem n1044_4_2j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_4j8 n1044_5_5j8
private theorem n1044_4_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨164029,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_5_4j10 n1044_5_5j10
private theorem n1044_6_12j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨10499787,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_12v (by simp) n1044_6_12t7
private theorem n1044_6_12j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨10499787,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_12v (by simp) n1044_6_12t8
private theorem n1044_6_12j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨10499787,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_12v (by simp) n1044_6_12t10
private theorem n1044_6_13j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10499787,26214400,by decide,by decide⟩ : ℚ) (⟨1312729,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_13v (by simp) n1044_6_13t7
private theorem n1044_6_13j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10499787,26214400,by decide,by decide⟩ : ℚ) (⟨1312729,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_13v (by simp) n1044_6_13t8
private theorem n1044_6_13j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10499787,26214400,by decide,by decide⟩ : ℚ) (⟨1312729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_13v (by simp) n1044_6_13t10
private theorem n1044_5_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨1312729,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_12j7 n1044_6_13j7
private theorem n1044_5_6j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨1312729,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_12j8 n1044_6_13j8
private theorem n1044_5_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨1312729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_6_12j10 n1044_6_13j10
private theorem n1044_5_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1312729,3276800,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_7v (by simp) n1044_5_7t10
private theorem n1044_6_14j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1312729,3276800,by decide,by decide⟩ : ℚ) (⟨2100797,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_14v (by simp) n1044_6_14t7
private theorem n1044_6_14j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1312729,3276800,by decide,by decide⟩ : ℚ) (⟨2100797,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_14v (by simp) n1044_6_14t8
private theorem n1044_6_15j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2100797,5242880,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_15v (by simp) n1044_6_15t7
private theorem n1044_6_15j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2100797,5242880,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_15v (by simp) n1044_6_15t8
private theorem n1044_5_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1312729,3276800,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_14j7 n1044_6_15j7
private theorem n1044_5_7j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1312729,3276800,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_14j8 n1044_6_15j8
private theorem n1044_4_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_6j7 n1044_5_7j7
private theorem n1044_4_3j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_6j8 n1044_5_7j8
private theorem n1044_4_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164029,409600,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_5_6j10 n1044_5_7j10
private theorem n1044_3_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_4_2j7 n1044_4_3j7
private theorem n1044_3_1j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_4_2j8 n1044_4_3j8
private theorem n1044_3_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20491,51200,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_4_2j10 n1044_4_3j10
private theorem n1044_2_0j6 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1044_3_0j6 n1044_3_1j6
private theorem n1044_2_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_3_0j7 n1044_3_1j7
private theorem n1044_2_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_3_0j8 n1044_3_1j8
private theorem n1044_2_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨513,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_3_0j10 n1044_3_1j10
private theorem n1044_2_1j6 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes80) n1044_2_1v (fun _ => activeSpan80) n1044_2_1t6
private theorem n1044_5_8j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨1313879,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_8v (by simp) n1044_5_8t10
private theorem n1044_6_16j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨10508591,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_16v (by simp) n1044_6_16t7
private theorem n1044_6_16j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨10508591,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_16v (by simp) n1044_6_16t8
private theorem n1044_6_17j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10508591,26214400,by decide,by decide⟩ : ℚ) (⟨1313879,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_17v (by simp) n1044_6_17t7
private theorem n1044_6_17j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10508591,26214400,by decide,by decide⟩ : ℚ) (⟨1313879,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_17v (by simp) n1044_6_17t8
private theorem n1044_5_8j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨1313879,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_16j7 n1044_6_17j7
private theorem n1044_5_8j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨1313879,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_16j8 n1044_6_17j8
private theorem n1044_5_9j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1313879,3276800,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_9v (by simp) n1044_5_9t10
private theorem n1044_6_18j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1313879,3276800,by decide,by decide⟩ : ℚ) (⟨10513557,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_18v (by simp) n1044_6_18t7
private theorem n1044_6_18j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1313879,3276800,by decide,by decide⟩ : ℚ) (⟨10513557,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_18v (by simp) n1044_6_18t8
private theorem n1044_6_19j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10513557,26214400,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_19v (by simp) n1044_6_19t7
private theorem n1044_6_19j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨10513557,26214400,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_19v (by simp) n1044_6_19t8
private theorem n1044_5_9j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1313879,3276800,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_18j7 n1044_6_19j7
private theorem n1044_5_9j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1313879,3276800,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_18j8 n1044_6_19j8
private theorem n1044_4_4j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_8j7 n1044_5_9j7
private theorem n1044_4_4j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_8j8 n1044_5_9j8
private theorem n1044_4_4j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨32863,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_5_8j10 n1044_5_9j10
private theorem n1044_5_10j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨1315197,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_10v (by simp) n1044_5_10t10
private theorem n1044_6_20j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨2103767,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_20v (by simp) n1044_6_20t7
private theorem n1044_6_20j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨2103767,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_20v (by simp) n1044_6_20t8
private theorem n1044_6_21j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2103767,5242880,by decide,by decide⟩ : ℚ) (⟨1315197,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_21v (by simp) n1044_6_21t7
private theorem n1044_6_21j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2103767,5242880,by decide,by decide⟩ : ℚ) (⟨1315197,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_6_21v (by simp) n1044_6_21t8
private theorem n1044_5_10j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨1315197,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_6_20j7 n1044_6_21j7
private theorem n1044_5_10j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨1315197,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_6_20j8 n1044_6_21j8
private theorem n1044_5_11j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1315197,3276800,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_11v (by simp) n1044_5_11t7
private theorem n1044_5_11j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1315197,3276800,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_11v (by simp) n1044_5_11t8
private theorem n1044_5_11j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1315197,3276800,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_11v (by simp) n1044_5_11t10
private theorem n1044_4_5j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_10j7 n1044_5_11j7
private theorem n1044_4_5j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_10j8 n1044_5_11j8
private theorem n1044_4_5j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨32863,81920,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_5_10j10 n1044_5_11j10
private theorem n1044_3_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_4_4j7 n1044_4_5j7
private theorem n1044_3_2j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_4_4j8 n1044_4_5j8
private theorem n1044_3_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨20561,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_4_4j10 n1044_4_5j10
private theorem n1044_4_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨164673,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_6v (by simp) n1044_4_6t10
private theorem n1044_5_12j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨263327,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_12v (by simp) n1044_5_12t7
private theorem n1044_5_12j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨263327,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_12v (by simp) n1044_5_12t8
private theorem n1044_5_13j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨263327,655360,by decide,by decide⟩ : ℚ) (⟨164673,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_13v (by simp) n1044_5_13t7
private theorem n1044_5_13j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨263327,655360,by decide,by decide⟩ : ℚ) (⟨164673,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_13v (by simp) n1044_5_13t8
private theorem n1044_4_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨164673,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_12j7 n1044_5_13j7
private theorem n1044_4_6j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨164673,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_12j8 n1044_5_13j8
private theorem n1044_4_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164673,409600,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_7v (by simp) n1044_4_7t10
private theorem n1044_5_14j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164673,409600,by decide,by decide⟩ : ℚ) (⟨263629,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_14v (by simp) n1044_5_14t7
private theorem n1044_5_14j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164673,409600,by decide,by decide⟩ : ℚ) (⟨263629,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_14v (by simp) n1044_5_14t8
private theorem n1044_5_15j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨263629,655360,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_15v (by simp) n1044_5_15t7
private theorem n1044_5_15j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨263629,655360,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_15v (by simp) n1044_5_15t8
private theorem n1044_4_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164673,409600,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_14j7 n1044_5_15j7
private theorem n1044_4_7j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨164673,409600,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_14j8 n1044_5_15j8
private theorem n1044_3_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_4_6j7 n1044_4_7j7
private theorem n1044_3_3j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_4_6j8 n1044_4_7j8
private theorem n1044_3_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨20561,51200,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_4_6j10 n1044_4_7j10
private theorem n1044_2_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_3_2j7 n1044_3_3j7
private theorem n1044_2_1j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_3_2j8 n1044_3_3j8
private theorem n1044_2_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨513,1280,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_3_2j10 n1044_3_3j10
private theorem n1044_1_0j6 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1044_2_0j6 n1044_2_1j6
private theorem n1044_1_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_2_0j7 n1044_2_1j7
private theorem n1044_1_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_2_0j8 n1044_2_1j8
private theorem n1044_1_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨161,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_2_0j10 n1044_2_1j10
private theorem n1044_1_1j6 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes80) n1044_1_1v (fun _ => activeSpan80) n1044_1_1t6
private theorem n1044_4_8j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨33011,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_8v (by simp) n1044_4_8t10
private theorem n1044_5_16j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨1319679,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_16v (by simp) n1044_5_16t7
private theorem n1044_5_16j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨1319679,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_16v (by simp) n1044_5_16t8
private theorem n1044_5_17j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1319679,3276800,by decide,by decide⟩ : ℚ) (⟨33011,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_17v (by simp) n1044_5_17t7
private theorem n1044_5_17j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨1319679,3276800,by decide,by decide⟩ : ℚ) (⟨33011,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_5_17v (by simp) n1044_5_17t8
private theorem n1044_4_8j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨33011,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_5_16j7 n1044_5_17j7
private theorem n1044_4_8j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨33011,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_5_16j8 n1044_5_17j8
private theorem n1044_4_9j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨33011,81920,by decide,by decide⟩ : ℚ) (⟨4131,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_9v (by simp) n1044_4_9t7
private theorem n1044_4_9j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨33011,81920,by decide,by decide⟩ : ℚ) (⟨4131,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_9v (by simp) n1044_4_9t8
private theorem n1044_4_9j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨33011,81920,by decide,by decide⟩ : ℚ) (⟨4131,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_9v (by simp) n1044_4_9t10
private theorem n1044_3_4j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨4131,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_4_8j7 n1044_4_9j7
private theorem n1044_3_4j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨4131,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_4_8j8 n1044_4_9j8
private theorem n1044_3_4j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨4131,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_4_8j10 n1044_4_9j10
private theorem n1044_4_10j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4131,10240,by decide,by decide⟩ : ℚ) (⟨165413,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_10v (by simp) n1044_4_10t7
private theorem n1044_4_10j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4131,10240,by decide,by decide⟩ : ℚ) (⟨165413,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_10v (by simp) n1044_4_10t8
private theorem n1044_4_10j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4131,10240,by decide,by decide⟩ : ℚ) (⟨165413,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_10v (by simp) n1044_4_10t10
private theorem n1044_4_11j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨165413,409600,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_11v (by simp) n1044_4_11t7
private theorem n1044_4_11j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨165413,409600,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_11v (by simp) n1044_4_11t8
private theorem n1044_4_11j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨165413,409600,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_11v (by simp) n1044_4_11t10
private theorem n1044_3_5j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4131,10240,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_4_10j7 n1044_4_11j7
private theorem n1044_3_5j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4131,10240,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_4_10j8 n1044_4_11j8
private theorem n1044_3_5j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨4131,10240,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_4_10j10 n1044_4_11j10
private theorem n1044_2_2j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_3_4j7 n1044_3_5j7
private theorem n1044_2_2j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_3_4j8 n1044_3_5j8
private theorem n1044_2_2j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨2587,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_3_4j10 n1044_3_5j10
private theorem n1044_4_12j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨165699,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_12v (by simp) n1044_4_12t7
private theorem n1044_4_12j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨165699,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_12v (by simp) n1044_4_12t8
private theorem n1044_4_12j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨165699,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_12v (by simp) n1044_4_12t10
private theorem n1044_4_13j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨165699,409600,by decide,by decide⟩ : ℚ) (⟨829,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_13v (by simp) n1044_4_13t7
private theorem n1044_4_13j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨165699,409600,by decide,by decide⟩ : ℚ) (⟨829,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_13v (by simp) n1044_4_13t8
private theorem n1044_4_13j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨165699,409600,by decide,by decide⟩ : ℚ) (⟨829,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_4_13v (by simp) n1044_4_13t10
private theorem n1044_3_6j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨829,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_4_12j7 n1044_4_13j7
private theorem n1044_3_6j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨829,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_4_12j8 n1044_4_13j8
private theorem n1044_3_6j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨829,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_4_12j10 n1044_4_13j10
private theorem n1044_3_7j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨829,2048,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_3_7v (by simp) n1044_3_7t7
private theorem n1044_3_7j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨829,2048,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_3_7v (by simp) n1044_3_7t8
private theorem n1044_3_7j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨829,2048,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1044_3_7v (by simp) n1044_3_7t10
private theorem n1044_2_3j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_3_6j7 n1044_3_7j7
private theorem n1044_2_3j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_3_6j8 n1044_3_7j8
private theorem n1044_2_3j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2587,6400,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_3_6j10 n1044_3_7j10
private theorem n1044_1_1j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_2_2j7 n1044_2_3j7
private theorem n1044_1_1j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_2_2j8 n1044_2_3j8
private theorem n1044_1_1j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨161,400,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_2_2j10 n1044_2_3j10
private theorem n1044_0_0j6 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1044_1_0j6 n1044_1_1j6
private theorem n1044_0_0j7 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1044_1_0j7 n1044_1_1j7
private theorem n1044_0_0j8 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1044_1_0j8 n1044_1_1j8
private theorem n1044_0_0j10 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1044_1_0j10 n1044_1_1j10
private theorem n1044_0_0j4 : SpanFeatureComponent (atomOwner ⟨1044,by decide⟩) 80 (⟨2,5,by decide,by decide⟩ : ℚ) (⟨81,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion87.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1044_valid endpointValue1045_valid endpointPass1044_4
theorem atomReplay1044 : Numerics.SpanFeatureBounds (atomOwner ⟨1044,by decide⟩) (atomSpan ⟨1044,by decide⟩) (atomLeft ⟨1044,by decide⟩) (atomRight ⟨1044,by decide⟩) := by
  have hs : atomSpan ⟨1044,by decide⟩ = 80 := by decide +kernel
  have hl : atomLeft ⟨1044,by decide⟩ = (⟨2,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1044,by decide⟩ = (⟨81,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1044_0_0j0
  · exact n1044_0_0j1
  · exact n1044_0_0j2
  · exact n1044_0_0j3
  · exact n1044_0_0j4
  · exact n1044_0_0j5
  · exact n1044_0_0j6
  · exact n1044_0_0j7
  · exact n1044_0_0j8
  · exact n1044_0_0j9
  · exact n1044_0_0j10
private theorem n1045_0_0j0 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_0_0v (by simp) n1045_0_0t0
private theorem n1045_0_0j1 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_0_0v (by simp) n1045_0_0t1
private theorem n1045_0_0j2 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_0_0v (by simp) n1045_0_0t2
private theorem n1045_0_0j3 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_0_0v (by simp) n1045_0_0t3
private theorem n1045_0_0j6 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes81) n1045_0_0v (fun _ => activeSpan81) n1045_0_0t6
private theorem n1045_0_0j9 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_0_0v (by simp) n1045_0_0t9
private theorem n1045_1_0j5 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_1_0v (by simp) n1045_1_0t5
private theorem n1045_2_0j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨70001,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_2_0v (by simp) n1045_2_0t7
private theorem n1045_2_0j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨70001,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_2_0v (by simp) n1045_2_0t8
private theorem n1045_2_0j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨70001,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_2_0v (by simp) n1045_2_0t10
private theorem n1045_2_1j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨70001,172800,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_2_1v (by simp) n1045_2_1t10
private theorem n1045_3_2j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨70001,172800,by decide,by decide⟩ : ℚ) (⟨20747,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_3_2v (by simp) n1045_3_2t7
private theorem n1045_3_2j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨70001,172800,by decide,by decide⟩ : ℚ) (⟨20747,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_3_2v (by simp) n1045_3_2t8
private theorem n1045_3_3j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨20747,51200,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_3_3v (by simp) n1045_3_3t7
private theorem n1045_3_3j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨20747,51200,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_3_3v (by simp) n1045_3_3t8
private theorem n1045_2_1j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨70001,172800,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_3_2j7 n1045_3_3j7
private theorem n1045_2_1j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨70001,172800,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_3_2j8 n1045_3_3j8
private theorem n1045_1_0j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_2_0j7 n1045_2_1j7
private theorem n1045_1_0j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_2_0j8 n1045_2_1j8
private theorem n1045_1_0j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨2189,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_2_0j10 n1045_2_1j10
private theorem n1045_2_2j5 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_2_2v (by simp) n1045_2_2t5
private theorem n1045_3_4j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨560647,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_3_4v (by simp) n1045_3_4t10
private theorem n1045_4_8j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨166077,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_8v (by simp) n1045_4_8t7
private theorem n1045_4_8j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨166077,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_8v (by simp) n1045_4_8t8
private theorem n1045_4_9j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166077,409600,by decide,by decide⟩ : ℚ) (⟨560647,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_9v (by simp) n1045_4_9t7
private theorem n1045_4_9j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166077,409600,by decide,by decide⟩ : ℚ) (⟨560647,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_9v (by simp) n1045_4_9t8
private theorem n1045_3_4j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨560647,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_4_8j7 n1045_4_9j7
private theorem n1045_3_4j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨560647,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_4_8j8 n1045_4_9j8
private theorem n1045_4_10j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨560647,1382400,by decide,by decide⟩ : ℚ) (⟨4486357,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_10v (by simp) n1045_4_10t7
private theorem n1045_4_10j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨560647,1382400,by decide,by decide⟩ : ℚ) (⟨4486357,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_10v (by simp) n1045_4_10t8
private theorem n1045_4_10j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨560647,1382400,by decide,by decide⟩ : ℚ) (⟨4486357,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_10v (by simp) n1045_4_10t10
private theorem n1045_4_11j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4486357,11059200,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_11v (by simp) n1045_4_11t8
private theorem n1045_4_11j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4486357,11059200,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_11v (by simp) n1045_4_11t10
private theorem n1045_5_22j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4486357,11059200,by decide,by decide⟩ : ℚ) (⟨35895817,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_22v (by simp) n1045_5_22t7
private theorem n1045_5_23j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35895817,88473600,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_23v (by simp) n1045_5_23t7
private theorem n1045_4_11j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4486357,11059200,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_5_22j7 n1045_5_23j7
private theorem n1045_3_5j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨560647,1382400,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_4_10j7 n1045_4_11j7
private theorem n1045_3_5j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨560647,1382400,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_4_10j8 n1045_4_11j8
private theorem n1045_3_5j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨560647,1382400,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_4_10j10 n1045_4_11j10
private theorem n1045_2_2j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_3_4j7 n1045_3_5j7
private theorem n1045_2_2j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_3_4j8 n1045_3_5j8
private theorem n1045_2_2j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨2597,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_3_4j10 n1045_3_5j10
private theorem n1045_2_3j5 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_2_3v (by simp) n1045_2_3t5
private theorem n1045_4_12j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨4488947,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_4_12v (by simp) n1045_4_12t10
private theorem n1045_5_24j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨35906183,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_24v (by simp) n1045_5_24t7
private theorem n1045_5_24j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨35906183,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_24v (by simp) n1045_5_24t8
private theorem n1045_5_25j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35906183,88473600,by decide,by decide⟩ : ℚ) (⟨4488947,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_25v (by simp) n1045_5_25t7
private theorem n1045_5_25j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35906183,88473600,by decide,by decide⟩ : ℚ) (⟨4488947,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_25v (by simp) n1045_5_25t8
private theorem n1045_4_12j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨4488947,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_5_24j7 n1045_5_25j7
private theorem n1045_4_12j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨4488947,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_5_24j8 n1045_5_25j8
private theorem n1045_5_26j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4488947,11059200,by decide,by decide⟩ : ℚ) (⟨1330263,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_26v (by simp) n1045_5_26t7
private theorem n1045_5_26j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4488947,11059200,by decide,by decide⟩ : ℚ) (⟨1330263,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_26v (by simp) n1045_5_26t8
private theorem n1045_5_26j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4488947,11059200,by decide,by decide⟩ : ℚ) (⟨1330263,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_26v (by simp) n1045_5_26t10
private theorem n1045_5_27j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨1330263,3276800,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_27v (by simp) n1045_5_27t8
private theorem n1045_5_27j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨1330263,3276800,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_27v (by simp) n1045_5_27t10
private theorem n1045_6_54j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨1330263,3276800,by decide,by decide⟩ : ℚ) (⟨287359289,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_54v (by simp) n1045_6_54t7
private theorem n1045_6_55j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287359289,707788800,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_55v (by simp) n1045_6_55t7
private theorem n1045_5_27j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨1330263,3276800,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_6_54j7 n1045_6_55j7
private theorem n1045_4_13j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4488947,11059200,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_5_26j7 n1045_5_27j7
private theorem n1045_4_13j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4488947,11059200,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_5_26j8 n1045_5_27j8
private theorem n1045_4_13j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨4488947,11059200,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_5_26j10 n1045_5_27j10
private theorem n1045_3_6j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_4_12j7 n1045_4_13j7
private theorem n1045_3_6j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_4_12j8 n1045_4_13j8
private theorem n1045_3_6j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨561293,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_4_12j10 n1045_4_13j10
private theorem n1045_5_28j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨35928523,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_5_28v (by simp) n1045_5_28t10
private theorem n1045_6_56j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨10644629,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_56v (by simp) n1045_6_56t7
private theorem n1045_6_56j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨10644629,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_56v (by simp) n1045_6_56t8
private theorem n1045_6_57j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10644629,26214400,by decide,by decide⟩ : ℚ) (⟨35928523,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_57v (by simp) n1045_6_57t7
private theorem n1045_6_57j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10644629,26214400,by decide,by decide⟩ : ℚ) (⟨35928523,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_57v (by simp) n1045_6_57t8
private theorem n1045_5_28j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨35928523,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_6_56j7 n1045_6_57j7
private theorem n1045_5_28j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨35928523,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_6_56j8 n1045_6_57j8
private theorem n1045_6_58j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35928523,88473600,by decide,by decide⟩ : ℚ) (⟨287451613,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_58v (by simp) n1045_6_58t7
private theorem n1045_6_58j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35928523,88473600,by decide,by decide⟩ : ℚ) (⟨287451613,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_58v (by simp) n1045_6_58t8
private theorem n1045_6_58j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35928523,88473600,by decide,by decide⟩ : ℚ) (⟨287451613,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_58v (by simp) n1045_6_58t10
private theorem n1045_6_59j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287451613,707788800,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_59v (by simp) n1045_6_59t7
private theorem n1045_6_59j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287451613,707788800,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_59v (by simp) n1045_6_59t8
private theorem n1045_6_59j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287451613,707788800,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_59v (by simp) n1045_6_59t10
private theorem n1045_5_29j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35928523,88473600,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_6_58j7 n1045_6_59j7
private theorem n1045_5_29j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35928523,88473600,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_6_58j8 n1045_6_59j8
private theorem n1045_5_29j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35928523,88473600,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_6_58j10 n1045_6_59j10
private theorem n1045_4_14j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_5_28j7 n1045_5_29j7
private theorem n1045_4_14j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_5_28j8 n1045_5_29j8
private theorem n1045_4_14j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨166363,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_5_28j10 n1045_5_29j10
private theorem n1045_6_60j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨287499131,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_6_60v (by simp) n1045_6_60t10
private theorem n1045_7_120j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨2299897367,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_120v (by simp) n1045_7_120t7
private theorem n1045_7_120j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨2299897367,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_120v (by simp) n1045_7_120t8
private theorem n1045_7_121j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2299897367,5662310400,by decide,by decide⟩ : ℚ) (⟨287499131,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_121v (by simp) n1045_7_121t7
private theorem n1045_7_121j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2299897367,5662310400,by decide,by decide⟩ : ℚ) (⟨287499131,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_121v (by simp) n1045_7_121t8
private theorem n1045_6_60j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨287499131,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_7_120j7 n1045_7_121j7
private theorem n1045_6_60j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨287499131,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_7_120j8 n1045_7_121j8
private theorem n1045_7_122j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287499131,707788800,by decide,by decide⟩ : ℚ) (⟨85188487,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_122v (by simp) n1045_7_122t7
private theorem n1045_7_122j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287499131,707788800,by decide,by decide⟩ : ℚ) (⟨85188487,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_122v (by simp) n1045_7_122t8
private theorem n1045_7_122j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287499131,707788800,by decide,by decide⟩ : ℚ) (⟨85188487,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_122v (by simp) n1045_7_122t10
private theorem n1045_7_123j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨85188487,209715200,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_123v (by simp) n1045_7_123t7
private theorem n1045_7_123j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨85188487,209715200,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_123v (by simp) n1045_7_123t8
private theorem n1045_7_123j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨85188487,209715200,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_123v (by simp) n1045_7_123t10
private theorem n1045_6_61j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287499131,707788800,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_7_122j7 n1045_7_123j7
private theorem n1045_6_61j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287499131,707788800,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_7_122j8 n1045_7_123j8
private theorem n1045_6_61j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨287499131,707788800,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_7_122j10 n1045_7_123j10
private theorem n1045_5_30j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_6_60j7 n1045_6_61j7
private theorem n1045_5_30j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_6_60j8 n1045_6_61j8
private theorem n1045_5_30j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨35940401,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_6_60j10 n1045_6_61j10
private theorem n1045_7_124j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_124v (by simp) n1045_7_124t7
private theorem n1045_7_124j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_124v (by simp) n1045_7_124t8
private theorem n1045_7_124j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_124v (by simp) n1045_7_124t10
private theorem n1045_7_125j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_7_125v (by simp) n1045_7_125t10
private theorem n1045_8_250j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) (⟨18402649597,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_250v (by simp) n1045_8_250t7
private theorem n1045_8_250j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) (⟨18402649597,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_250v (by simp) n1045_8_250t8
private theorem n1045_8_251j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨18402649597,45298483200,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_251v (by simp) n1045_8_251t7
private theorem n1045_8_251j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨18402649597,45298483200,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_251v (by simp) n1045_8_251t8
private theorem n1045_7_125j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_8_250j7 n1045_8_251j7
private theorem n1045_7_125j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300282587,5662310400,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_8_250j8 n1045_8_251j8
private theorem n1045_6_62j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_7_124j7 n1045_7_125j7
private theorem n1045_6_62j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_7_124j8 n1045_7_125j8
private theorem n1045_6_62j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨10649907,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_7_124j10 n1045_7_125j10
private theorem n1045_8_252j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨18403429787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_252v (by simp) n1045_8_252t7
private theorem n1045_8_252j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨18403429787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_252v (by simp) n1045_8_252t8
private theorem n1045_8_252j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨18403429787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_252v (by simp) n1045_8_252t10
private theorem n1045_8_253j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨18403429787,45298483200,by decide,by decide⟩ : ℚ) (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_253v (by simp) n1045_8_253t7
private theorem n1045_8_253j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨18403429787,45298483200,by decide,by decide⟩ : ℚ) (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_253v (by simp) n1045_8_253t8
private theorem n1045_8_253j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨18403429787,45298483200,by decide,by decide⟩ : ℚ) (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_253v (by simp) n1045_8_253t10
private theorem n1045_7_126j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_8_252j7 n1045_8_253j7
private theorem n1045_7_126j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_8_252j8 n1045_8_253j8
private theorem n1045_7_126j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_8_252j10 n1045_8_253j10
private theorem n1045_8_254j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) (⟨681637523,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_254v (by simp) n1045_8_254t7
private theorem n1045_8_254j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) (⟨681637523,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_254v (by simp) n1045_8_254t8
private theorem n1045_8_254j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) (⟨681637523,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_254v (by simp) n1045_8_254t10
private theorem n1045_8_255j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨681637523,1677721600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_255v (by simp) n1045_8_255t7
private theorem n1045_8_255j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨681637523,1677721600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_255v (by simp) n1045_8_255t8
private theorem n1045_8_255j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨681637523,1677721600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1045_8_255v (by simp) n1045_8_255t10
private theorem n1045_7_127j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_8_254j7 n1045_8_255j7
private theorem n1045_7_127j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_8_254j8 n1045_8_255j8
private theorem n1045_7_127j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2300477633,5662310400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_8_254j10 n1045_8_255j10
private theorem n1045_6_63j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_7_126j7 n1045_7_127j7
private theorem n1045_6_63j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_7_126j8 n1045_7_127j8
private theorem n1045_6_63j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨10649907,26214400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_7_126j10 n1045_7_127j10
private theorem n1045_5_31j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_6_62j7 n1045_6_63j7
private theorem n1045_5_31j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_6_62j8 n1045_6_63j8
private theorem n1045_5_31j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨35940401,88473600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_6_62j10 n1045_6_63j10
private theorem n1045_4_15j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_5_30j7 n1045_5_31j7
private theorem n1045_4_15j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_5_30j8 n1045_5_31j8
private theorem n1045_4_15j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨166363,409600,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_5_30j10 n1045_5_31j10
private theorem n1045_3_7j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_4_14j7 n1045_4_15j7
private theorem n1045_3_7j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_4_14j8 n1045_4_15j8
private theorem n1045_3_7j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨561293,1382400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_4_14j10 n1045_4_15j10
private theorem n1045_2_3j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_3_6j7 n1045_3_7j7
private theorem n1045_2_3j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_3_6j8 n1045_3_7j8
private theorem n1045_2_3j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2597,6400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_3_6j10 n1045_3_7j10
private theorem n1045_1_1j5 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1045_2_2j5 n1045_2_3j5
private theorem n1045_1_1j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_2_2j7 n1045_2_3j7
private theorem n1045_1_1j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_2_2j8 n1045_2_3j8
private theorem n1045_1_1j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨2189,5400,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_2_2j10 n1045_2_3j10
private theorem n1045_0_0j5 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1045_1_0j5 n1045_1_1j5
private theorem n1045_0_0j7 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1045_1_0j7 n1045_1_1j7
private theorem n1045_0_0j8 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1045_1_0j8 n1045_1_1j8
private theorem n1045_0_0j10 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1045_1_0j10 n1045_1_1j10
private theorem n1045_0_0j4 : SpanFeatureComponent (atomOwner ⟨1045,by decide⟩) 81 (⟨81,200,by decide,by decide⟩ : ℚ) (⟨1097,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion88.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1045_valid endpointValue1046_valid endpointPass1045_4
theorem atomReplay1045 : Numerics.SpanFeatureBounds (atomOwner ⟨1045,by decide⟩) (atomSpan ⟨1045,by decide⟩) (atomLeft ⟨1045,by decide⟩) (atomRight ⟨1045,by decide⟩) := by
  have hs : atomSpan ⟨1045,by decide⟩ = 81 := by decide +kernel
  have hl : atomLeft ⟨1045,by decide⟩ = (⟨81,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1045,by decide⟩ = (⟨1097,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1045_0_0j0
  · exact n1045_0_0j1
  · exact n1045_0_0j2
  · exact n1045_0_0j3
  · exact n1045_0_0j4
  · exact n1045_0_0j5
  · exact n1045_0_0j6
  · exact n1045_0_0j7
  · exact n1045_0_0j8
  · exact n1045_0_0j9
  · exact n1045_0_0j10
private theorem n1046_0_0j0 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_0_0v (by simp) n1046_0_0t0
private theorem n1046_0_0j1 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_0_0v (by simp) n1046_0_0t1
private theorem n1046_0_0j2 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_0_0v (by simp) n1046_0_0t2
private theorem n1046_0_0j3 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_0_0v (by simp) n1046_0_0t3
private theorem n1046_0_0j5 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_0_0v (by simp) n1046_0_0t5
private theorem n1046_0_0j9 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_0_0v (by simp) n1046_0_0t9
private theorem n1046_2_0j6 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes81) n1046_2_0v (fun _ => activeSpan81) n1046_2_0t6
private theorem n1046_9_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨18404999551,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_0v (by simp) n1046_9_0t7
private theorem n1046_9_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨18404999551,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_0v (by simp) n1046_9_0t8
private theorem n1046_9_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨18404999551,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_0v (by simp) n1046_9_0t10
private theorem n1046_9_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨18404999551,45298483200,by decide,by decide⟩ : ℚ) (⟨85210157,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_1v (by simp) n1046_9_1t7
private theorem n1046_9_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨18404999551,45298483200,by decide,by decide⟩ : ℚ) (⟨85210157,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_1v (by simp) n1046_9_1t8
private theorem n1046_9_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨18404999551,45298483200,by decide,by decide⟩ : ℚ) (⟨85210157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_1v (by simp) n1046_9_1t10
private theorem n1046_8_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨85210157,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_9_0j7 n1046_9_1j7
private theorem n1046_8_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨85210157,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_9_0j8 n1046_9_1j8
private theorem n1046_8_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨85210157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_9_0j10 n1046_9_1j10
private theorem n1046_9_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85210157,209715200,by decide,by decide⟩ : ℚ) (⟨18405789029,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_2v (by simp) n1046_9_2t7
private theorem n1046_9_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85210157,209715200,by decide,by decide⟩ : ℚ) (⟨18405789029,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_2v (by simp) n1046_9_2t8
private theorem n1046_9_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85210157,209715200,by decide,by decide⟩ : ℚ) (⟨18405789029,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_2v (by simp) n1046_9_2t10
private theorem n1046_9_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨18405789029,45298483200,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_3v (by simp) n1046_9_3t7
private theorem n1046_9_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨18405789029,45298483200,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_3v (by simp) n1046_9_3t8
private theorem n1046_9_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨18405789029,45298483200,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_3v (by simp) n1046_9_3t10
private theorem n1046_8_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85210157,209715200,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_9_2j7 n1046_9_3j7
private theorem n1046_8_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85210157,209715200,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_9_2j8 n1046_9_3j8
private theorem n1046_8_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85210157,209715200,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_9_2j10 n1046_9_3j10
private theorem n1046_7_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_8_0j7 n1046_8_1j7
private theorem n1046_7_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_8_0j8 n1046_8_1j8
private theorem n1046_7_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨287596639,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_8_0j10 n1046_8_1j10
private theorem n1046_8_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_2v (by simp) n1046_8_2t10
private theorem n1046_9_4j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨681725241,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_4v (by simp) n1046_9_4t7
private theorem n1046_9_4j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨681725241,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_4v (by simp) n1046_9_4t8
private theorem n1046_9_5j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨681725241,1677721600,by decide,by decide⟩ : ℚ) (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_5v (by simp) n1046_9_5t7
private theorem n1046_9_5j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨681725241,1677721600,by decide,by decide⟩ : ℚ) (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_9_5v (by simp) n1046_9_5t8
private theorem n1046_8_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_9_4j7 n1046_9_5j7
private theorem n1046_8_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_9_4j8 n1046_9_5j8
private theorem n1046_8_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_3v (by simp) n1046_8_3t7
private theorem n1046_8_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_3v (by simp) n1046_8_3t8
private theorem n1046_8_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2300872357,5662310400,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_3v (by simp) n1046_8_3t10
private theorem n1046_7_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_8_2j7 n1046_8_3j7
private theorem n1046_7_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_8_2j8 n1046_8_3j8
private theorem n1046_7_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287596639,707788800,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_8_2j10 n1046_8_3j10
private theorem n1046_6_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_7_0j7 n1046_7_1j7
private theorem n1046_6_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_7_0j8 n1046_7_1j8
private theorem n1046_6_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨1331581,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_7_0j10 n1046_7_1j10
private theorem n1046_8_4j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨2301071939,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_4v (by simp) n1046_8_4t7
private theorem n1046_8_4j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨2301071939,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_4v (by simp) n1046_8_4t8
private theorem n1046_8_4j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨2301071939,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_4v (by simp) n1046_8_4t10
private theorem n1046_8_5j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2301071939,5662310400,by decide,by decide⟩ : ℚ) (⟨287646533,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_5v (by simp) n1046_8_5t7
private theorem n1046_8_5j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2301071939,5662310400,by decide,by decide⟩ : ℚ) (⟨287646533,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_5v (by simp) n1046_8_5t8
private theorem n1046_8_5j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2301071939,5662310400,by decide,by decide⟩ : ℚ) (⟨287646533,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_5v (by simp) n1046_8_5t10
private theorem n1046_7_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨287646533,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_8_4j7 n1046_8_5j7
private theorem n1046_7_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨287646533,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_8_4j8 n1046_8_5j8
private theorem n1046_7_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨287646533,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_8_4j10 n1046_8_5j10
private theorem n1046_7_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287646533,707788800,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_3v (by simp) n1046_7_3t10
private theorem n1046_8_6j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287646533,707788800,by decide,by decide⟩ : ℚ) (⟨85232331,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_6v (by simp) n1046_8_6t7
private theorem n1046_8_6j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287646533,707788800,by decide,by decide⟩ : ℚ) (⟨85232331,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_6v (by simp) n1046_8_6t8
private theorem n1046_8_7j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85232331,209715200,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_7v (by simp) n1046_8_7t7
private theorem n1046_8_7j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨85232331,209715200,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_8_7v (by simp) n1046_8_7t8
private theorem n1046_7_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287646533,707788800,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_8_6j7 n1046_8_7j7
private theorem n1046_7_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287646533,707788800,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_8_6j8 n1046_8_7j8
private theorem n1046_6_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_7_2j7 n1046_7_3j7
private theorem n1046_6_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_7_2j8 n1046_7_3j8
private theorem n1046_6_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1331581,3276800,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_7_2j10 n1046_7_3j10
private theorem n1046_5_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_6_0j7 n1046_6_1j7
private theorem n1046_5_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_6_0j8 n1046_6_1j8
private theorem n1046_5_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨4494871,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_6_0j10 n1046_6_1j10
private theorem n1046_7_4j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨10655449,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_4v (by simp) n1046_7_4t7
private theorem n1046_7_4j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨10655449,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_4v (by simp) n1046_7_4t8
private theorem n1046_7_4j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨10655449,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_4v (by simp) n1046_7_4t10
private theorem n1046_7_5j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨10655449,26214400,by decide,by decide⟩ : ℚ) (⟨35965333,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_5v (by simp) n1046_7_5t7
private theorem n1046_7_5j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨10655449,26214400,by decide,by decide⟩ : ℚ) (⟨35965333,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_5v (by simp) n1046_7_5t8
private theorem n1046_7_5j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨10655449,26214400,by decide,by decide⟩ : ℚ) (⟨35965333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_5v (by simp) n1046_7_5t10
private theorem n1046_6_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨35965333,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_7_4j7 n1046_7_5j7
private theorem n1046_6_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨35965333,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_7_4j8 n1046_7_5j8
private theorem n1046_6_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨35965333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_7_4j10 n1046_7_5j10
private theorem n1046_6_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35965333,88473600,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_3v (by simp) n1046_6_3t10
private theorem n1046_7_6j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35965333,88473600,by decide,by decide⟩ : ℚ) (⟨287748361,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_6v (by simp) n1046_7_6t7
private theorem n1046_7_6j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35965333,88473600,by decide,by decide⟩ : ℚ) (⟨287748361,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_6v (by simp) n1046_7_6t8
private theorem n1046_7_7j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287748361,707788800,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_7v (by simp) n1046_7_7t7
private theorem n1046_7_7j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287748361,707788800,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_7v (by simp) n1046_7_7t8
private theorem n1046_6_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35965333,88473600,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_7_6j7 n1046_7_7j7
private theorem n1046_6_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35965333,88473600,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_7_6j8 n1046_7_7j8
private theorem n1046_5_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_6_2j7 n1046_6_3j7
private theorem n1046_5_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_6_2j8 n1046_6_3j8
private theorem n1046_5_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4494871,11059200,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_6_2j10 n1046_6_3j10
private theorem n1046_4_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_5_0j7 n1046_5_1j7
private theorem n1046_4_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_5_0j8 n1046_5_1j8
private theorem n1046_4_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨20817,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_5_0j10 n1046_5_1j10
private theorem n1046_6_4j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨35978291,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_4v (by simp) n1046_6_4t10
private theorem n1046_7_8j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨287800199,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_8v (by simp) n1046_7_8t7
private theorem n1046_7_8j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨287800199,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_8v (by simp) n1046_7_8t8
private theorem n1046_7_9j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287800199,707788800,by decide,by decide⟩ : ℚ) (⟨35978291,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_9v (by simp) n1046_7_9t7
private theorem n1046_7_9j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨287800199,707788800,by decide,by decide⟩ : ℚ) (⟨35978291,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_7_9v (by simp) n1046_7_9t8
private theorem n1046_6_4j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨35978291,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_7_8j7 n1046_7_9j7
private theorem n1046_6_4j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨35978291,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_7_8j8 n1046_7_9j8
private theorem n1046_6_5j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35978291,88473600,by decide,by decide⟩ : ℚ) (⟨4498109,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_5v (by simp) n1046_6_5t7
private theorem n1046_6_5j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35978291,88473600,by decide,by decide⟩ : ℚ) (⟨4498109,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_5v (by simp) n1046_6_5t8
private theorem n1046_6_5j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨35978291,88473600,by decide,by decide⟩ : ℚ) (⟨4498109,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_5v (by simp) n1046_6_5t10
private theorem n1046_5_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨4498109,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_6_4j7 n1046_6_5j7
private theorem n1046_5_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨4498109,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_6_4j8 n1046_6_5j8
private theorem n1046_5_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨4498109,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_6_4j10 n1046_6_5j10
private theorem n1046_5_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4498109,11059200,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_3v (by simp) n1046_5_3t10
private theorem n1046_6_6j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4498109,11059200,by decide,by decide⟩ : ℚ) (⟨1333019,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_6v (by simp) n1046_6_6t7
private theorem n1046_6_6j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4498109,11059200,by decide,by decide⟩ : ℚ) (⟨1333019,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_6v (by simp) n1046_6_6t8
private theorem n1046_6_7j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1333019,3276800,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_7v (by simp) n1046_6_7t7
private theorem n1046_6_7j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1333019,3276800,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_7v (by simp) n1046_6_7t8
private theorem n1046_5_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4498109,11059200,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_6_6j7 n1046_6_7j7
private theorem n1046_5_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4498109,11059200,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_6_6j8 n1046_6_7j8
private theorem n1046_4_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_5_2j7 n1046_5_3j7
private theorem n1046_4_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_5_2j8 n1046_5_3j8
private theorem n1046_4_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20817,51200,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_5_2j10 n1046_5_3j10
private theorem n1046_3_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_4_0j7 n1046_4_1j7
private theorem n1046_3_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_4_0j8 n1046_4_1j8
private theorem n1046_3_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨70309,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_4_0j10 n1046_4_1j10
private theorem n1046_5_4j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨166721,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_4v (by simp) n1046_5_4t10
private theorem n1046_6_8j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨36004951,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_8v (by simp) n1046_6_8t7
private theorem n1046_6_8j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨36004951,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_8v (by simp) n1046_6_8t8
private theorem n1046_6_9j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨36004951,88473600,by decide,by decide⟩ : ℚ) (⟨166721,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_9v (by simp) n1046_6_9t7
private theorem n1046_6_9j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨36004951,88473600,by decide,by decide⟩ : ℚ) (⟨166721,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_6_9v (by simp) n1046_6_9t8
private theorem n1046_5_4j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨166721,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_6_8j7 n1046_6_9j7
private theorem n1046_5_4j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨166721,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_6_8j8 n1046_6_9j8
private theorem n1046_5_5j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨166721,409600,by decide,by decide⟩ : ℚ) (⟨562897,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_5v (by simp) n1046_5_5t7
private theorem n1046_5_5j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨166721,409600,by decide,by decide⟩ : ℚ) (⟨562897,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_5v (by simp) n1046_5_5t8
private theorem n1046_5_5j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨166721,409600,by decide,by decide⟩ : ℚ) (⟨562897,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_5v (by simp) n1046_5_5t10
private theorem n1046_4_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨562897,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_5_4j7 n1046_5_5j7
private theorem n1046_4_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨562897,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_5_4j8 n1046_5_5j8
private theorem n1046_4_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨562897,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_5_4j10 n1046_5_5j10
private theorem n1046_4_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨562897,1382400,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_3v (by simp) n1046_4_3t10
private theorem n1046_5_6j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨562897,1382400,by decide,by decide⟩ : ℚ) (⟨4504897,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_6v (by simp) n1046_5_6t7
private theorem n1046_5_6j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨562897,1382400,by decide,by decide⟩ : ℚ) (⟨4504897,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_6v (by simp) n1046_5_6t8
private theorem n1046_5_7j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4504897,11059200,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_7v (by simp) n1046_5_7t7
private theorem n1046_5_7j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4504897,11059200,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_7v (by simp) n1046_5_7t8
private theorem n1046_4_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨562897,1382400,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_5_6j7 n1046_5_7j7
private theorem n1046_4_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨562897,1382400,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_5_6j8 n1046_5_7j8
private theorem n1046_3_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_4_2j7 n1046_4_3j7
private theorem n1046_3_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_4_2j8 n1046_4_3j8
private theorem n1046_3_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70309,172800,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_4_2j10 n1046_4_3j10
private theorem n1046_2_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_3_0j7 n1046_3_1j7
private theorem n1046_2_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_3_0j8 n1046_3_1j8
private theorem n1046_2_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨163,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_3_0j10 n1046_3_1j10
private theorem n1046_2_1j6 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes81) n1046_2_1v (fun _ => activeSpan81) n1046_2_1t6
private theorem n1046_4_4j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨563759,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_4v (by simp) n1046_4_4t10
private theorem n1046_5_8j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨4508351,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_8v (by simp) n1046_5_8t7
private theorem n1046_5_8j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨4508351,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_8v (by simp) n1046_5_8t8
private theorem n1046_5_9j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4508351,11059200,by decide,by decide⟩ : ℚ) (⟨563759,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_9v (by simp) n1046_5_9t7
private theorem n1046_5_9j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨4508351,11059200,by decide,by decide⟩ : ℚ) (⟨563759,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_5_9v (by simp) n1046_5_9t8
private theorem n1046_4_4j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨563759,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_5_8j7 n1046_5_9j7
private theorem n1046_4_4j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨563759,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_5_8j8 n1046_5_9j8
private theorem n1046_4_5j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨563759,1382400,by decide,by decide⟩ : ℚ) (⟨70523,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_5v (by simp) n1046_4_5t7
private theorem n1046_4_5j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨563759,1382400,by decide,by decide⟩ : ℚ) (⟨70523,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_5v (by simp) n1046_4_5t8
private theorem n1046_4_5j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨563759,1382400,by decide,by decide⟩ : ℚ) (⟨70523,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_5v (by simp) n1046_4_5t10
private theorem n1046_3_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨70523,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_4_4j7 n1046_4_5j7
private theorem n1046_3_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨70523,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_4_4j8 n1046_4_5j8
private theorem n1046_3_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨70523,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_4_4j10 n1046_4_5j10
private theorem n1046_3_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70523,172800,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_3_3v (by simp) n1046_3_3t10
private theorem n1046_4_6j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70523,172800,by decide,by decide⟩ : ℚ) (⟨20911,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_6v (by simp) n1046_4_6t7
private theorem n1046_4_6j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70523,172800,by decide,by decide⟩ : ℚ) (⟨20911,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_6v (by simp) n1046_4_6t8
private theorem n1046_4_7j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20911,51200,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_7v (by simp) n1046_4_7t7
private theorem n1046_4_7j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨20911,51200,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_4_7v (by simp) n1046_4_7t8
private theorem n1046_3_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70523,172800,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_4_6j7 n1046_4_7j7
private theorem n1046_3_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨70523,172800,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_4_6j8 n1046_4_7j8
private theorem n1046_2_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_3_2j7 n1046_3_3j7
private theorem n1046_2_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_3_2j8 n1046_3_3j8
private theorem n1046_2_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨163,400,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_3_2j10 n1046_3_3j10
private theorem n1046_1_0j6 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1046_2_0j6 n1046_2_1j6
private theorem n1046_1_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_2_0j7 n1046_2_1j7
private theorem n1046_1_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_2_0j8 n1046_2_1j8
private theorem n1046_1_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨2207,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_2_0j10 n1046_2_1j10
private theorem n1046_1_1j6 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes81) n1046_1_1v (fun _ => activeSpan81) n1046_1_1t6
private theorem n1046_3_4j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨2619,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_3_4v (by simp) n1046_3_4t7
private theorem n1046_3_4j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨2619,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_3_4v (by simp) n1046_3_4t8
private theorem n1046_3_4j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨2619,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_3_4v (by simp) n1046_3_4t10
private theorem n1046_3_5j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2619,6400,by decide,by decide⟩ : ℚ) (⟨553,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_3_5v (by simp) n1046_3_5t7
private theorem n1046_3_5j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2619,6400,by decide,by decide⟩ : ℚ) (⟨553,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_3_5v (by simp) n1046_3_5t8
private theorem n1046_3_5j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2619,6400,by decide,by decide⟩ : ℚ) (⟨553,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_3_5v (by simp) n1046_3_5t10
private theorem n1046_2_2j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨553,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_3_4j7 n1046_3_5j7
private theorem n1046_2_2j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨553,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_3_4j8 n1046_3_5j8
private theorem n1046_2_2j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨553,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_3_4j10 n1046_3_5j10
private theorem n1046_2_3j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨553,1350,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_2_3v (by simp) n1046_2_3t7
private theorem n1046_2_3j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨553,1350,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_2_3v (by simp) n1046_2_3t8
private theorem n1046_2_3j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨553,1350,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1046_2_3v (by simp) n1046_2_3t10
private theorem n1046_1_1j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_2_2j7 n1046_2_3j7
private theorem n1046_1_1j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_2_2j8 n1046_2_3j8
private theorem n1046_1_1j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨2207,5400,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_2_2j10 n1046_2_3j10
private theorem n1046_0_0j6 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1046_1_0j6 n1046_1_1j6
private theorem n1046_0_0j7 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1046_1_0j7 n1046_1_1j7
private theorem n1046_0_0j8 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1046_1_0j8 n1046_1_1j8
private theorem n1046_0_0j10 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1046_1_0j10 n1046_1_1j10
private theorem n1046_0_0j4 : SpanFeatureComponent (atomOwner ⟨1046,by decide⟩) 81 (⟨1097,2700,by decide,by decide⟩ : ℚ) (⟨41,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion88.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1046_valid endpointValue1047_valid endpointPass1046_4
theorem atomReplay1046 : Numerics.SpanFeatureBounds (atomOwner ⟨1046,by decide⟩) (atomSpan ⟨1046,by decide⟩) (atomLeft ⟨1046,by decide⟩) (atomRight ⟨1046,by decide⟩) := by
  have hs : atomSpan ⟨1046,by decide⟩ = 81 := by decide +kernel
  have hl : atomLeft ⟨1046,by decide⟩ = (⟨1097,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1046,by decide⟩ = (⟨41,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1046_0_0j0
  · exact n1046_0_0j1
  · exact n1046_0_0j2
  · exact n1046_0_0j3
  · exact n1046_0_0j4
  · exact n1046_0_0j5
  · exact n1046_0_0j6
  · exact n1046_0_0j7
  · exact n1046_0_0j8
  · exact n1046_0_0j9
  · exact n1046_0_0j10
private theorem n1047_0_0j0 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_0_0v (by simp) n1047_0_0t0
private theorem n1047_0_0j1 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_0_0v (by simp) n1047_0_0t1
private theorem n1047_0_0j2 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_0_0v (by simp) n1047_0_0t2
private theorem n1047_0_0j3 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_0_0v (by simp) n1047_0_0t3
private theorem n1047_0_0j9 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_0_0v (by simp) n1047_0_0t9
private theorem n1047_1_0j5 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_1_0v (by simp) n1047_1_0t5
private theorem n1047_1_0j6 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes82) n1047_1_0v (fun _ => activeSpan82) n1047_1_0t6
private theorem n1047_2_0j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨277,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_2_0v (by simp) n1047_2_0t7
private theorem n1047_2_0j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨277,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_2_0v (by simp) n1047_2_0t8
private theorem n1047_2_0j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨277,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_2_0v (by simp) n1047_2_0t10
private theorem n1047_2_1j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨277,675,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_2_1v (by simp) n1047_2_1t10
private theorem n1047_3_2j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨277,675,by decide,by decide⟩ : ℚ) (⟨2629,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_3_2v (by simp) n1047_3_2t7
private theorem n1047_3_2j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨277,675,by decide,by decide⟩ : ℚ) (⟨2629,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_3_2v (by simp) n1047_3_2t8
private theorem n1047_3_3j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2629,6400,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_3_3v (by simp) n1047_3_3t7
private theorem n1047_3_3j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2629,6400,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_3_3v (by simp) n1047_3_3t8
private theorem n1047_2_1j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨277,675,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_3_2j7 n1047_3_3j7
private theorem n1047_2_1j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨277,675,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_3_2j8 n1047_3_3j8
private theorem n1047_1_0j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_2_0j7 n1047_2_1j7
private theorem n1047_1_0j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_2_0j8 n1047_2_1j8
private theorem n1047_1_0j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨2221,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_2_0j10 n1047_2_1j10
private theorem n1047_1_1j6 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes82) n1047_1_1v (fun _ => activeSpan82) n1047_1_1t6
private theorem n1047_2_2j5 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_2_2v (by simp) n1047_2_2t5
private theorem n1047_3_4j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨71173,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_3_4v (by simp) n1047_3_4t10
private theorem n1047_4_8j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨21073,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_8v (by simp) n1047_4_8t7
private theorem n1047_4_8j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨21073,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_8v (by simp) n1047_4_8t8
private theorem n1047_4_9j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21073,51200,by decide,by decide⟩ : ℚ) (⟨71173,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_9v (by simp) n1047_4_9t7
private theorem n1047_4_9j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21073,51200,by decide,by decide⟩ : ℚ) (⟨71173,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_9v (by simp) n1047_4_9t8
private theorem n1047_3_4j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨71173,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_4_8j7 n1047_4_9j7
private theorem n1047_3_4j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨71173,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_4_8j8 n1047_4_9j8
private theorem n1047_4_10j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71173,172800,by decide,by decide⟩ : ℚ) (⟨569809,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_10v (by simp) n1047_4_10t7
private theorem n1047_4_10j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71173,172800,by decide,by decide⟩ : ℚ) (⟨569809,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_10v (by simp) n1047_4_10t8
private theorem n1047_4_10j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71173,172800,by decide,by decide⟩ : ℚ) (⟨569809,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_10v (by simp) n1047_4_10t10
private theorem n1047_4_11j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨569809,1382400,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_11v (by simp) n1047_4_11t7
private theorem n1047_4_11j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨569809,1382400,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_11v (by simp) n1047_4_11t8
private theorem n1047_4_11j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨569809,1382400,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_11v (by simp) n1047_4_11t10
private theorem n1047_3_5j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71173,172800,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_4_10j7 n1047_4_11j7
private theorem n1047_3_5j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71173,172800,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_4_10j8 n1047_4_11j8
private theorem n1047_3_5j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71173,172800,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_4_10j10 n1047_4_11j10
private theorem n1047_2_2j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_3_4j7 n1047_3_5j7
private theorem n1047_2_2j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_3_4j8 n1047_3_5j8
private theorem n1047_2_2j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨33,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_3_4j10 n1047_3_5j10
private theorem n1047_3_6j5 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_3_6v (by simp) n1047_3_6t5
private theorem n1047_4_12j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨570671,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_4_12v (by simp) n1047_4_12t10
private theorem n1047_5_24j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨4563647,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_24v (by simp) n1047_5_24t7
private theorem n1047_5_24j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨4563647,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_24v (by simp) n1047_5_24t8
private theorem n1047_5_25j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4563647,11059200,by decide,by decide⟩ : ℚ) (⟨570671,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_25v (by simp) n1047_5_25t7
private theorem n1047_5_25j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4563647,11059200,by decide,by decide⟩ : ℚ) (⟨570671,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_25v (by simp) n1047_5_25t8
private theorem n1047_4_12j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨570671,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_5_24j7 n1047_5_25j7
private theorem n1047_4_12j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨570671,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_5_24j8 n1047_5_25j8
private theorem n1047_5_26j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨570671,1382400,by decide,by decide⟩ : ℚ) (⟨169151,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_26v (by simp) n1047_5_26t7
private theorem n1047_5_26j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨570671,1382400,by decide,by decide⟩ : ℚ) (⟨169151,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_26v (by simp) n1047_5_26t8
private theorem n1047_5_26j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨570671,1382400,by decide,by decide⟩ : ℚ) (⟨169151,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_26v (by simp) n1047_5_26t10
private theorem n1047_5_27j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨169151,409600,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_27v (by simp) n1047_5_27t7
private theorem n1047_5_27j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨169151,409600,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_27v (by simp) n1047_5_27t8
private theorem n1047_5_27j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨169151,409600,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_27v (by simp) n1047_5_27t10
private theorem n1047_4_13j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨570671,1382400,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_5_26j7 n1047_5_27j7
private theorem n1047_4_13j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨570671,1382400,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_5_26j8 n1047_5_27j8
private theorem n1047_4_13j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨570671,1382400,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_5_26j10 n1047_5_27j10
private theorem n1047_3_6j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_4_12j7 n1047_4_13j7
private theorem n1047_3_6j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_4_12j8 n1047_4_13j8
private theorem n1047_3_6j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨71387,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_4_12j10 n1047_4_13j10
private theorem n1047_3_7j5 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_3_7v (by simp) n1047_3_7t5
private theorem n1047_5_28j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨914087,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_5_28v (by simp) n1047_5_28t10
private theorem n1047_6_56j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨1353957,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_56v (by simp) n1047_6_56t7
private theorem n1047_6_56j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨1353957,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_56v (by simp) n1047_6_56t8
private theorem n1047_6_57j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨1353957,3276800,by decide,by decide⟩ : ℚ) (⟨914087,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_57v (by simp) n1047_6_57t7
private theorem n1047_6_57j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨1353957,3276800,by decide,by decide⟩ : ℚ) (⟨914087,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_57v (by simp) n1047_6_57t8
private theorem n1047_5_28j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨914087,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_6_56j7 n1047_6_57j7
private theorem n1047_5_28j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨914087,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_6_56j8 n1047_6_57j8
private theorem n1047_6_58j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨914087,2211840,by decide,by decide⟩ : ℚ) (⟨36570061,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_58v (by simp) n1047_6_58t7
private theorem n1047_6_58j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨914087,2211840,by decide,by decide⟩ : ℚ) (⟨36570061,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_58v (by simp) n1047_6_58t8
private theorem n1047_6_58j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨914087,2211840,by decide,by decide⟩ : ℚ) (⟨36570061,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_58v (by simp) n1047_6_58t10
private theorem n1047_6_59j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36570061,88473600,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_59v (by simp) n1047_6_59t7
private theorem n1047_6_59j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36570061,88473600,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_59v (by simp) n1047_6_59t8
private theorem n1047_6_59j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36570061,88473600,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_59v (by simp) n1047_6_59t10
private theorem n1047_5_29j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨914087,2211840,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_6_58j7 n1047_6_59j7
private theorem n1047_5_29j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨914087,2211840,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_6_58j8 n1047_6_59j8
private theorem n1047_5_29j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨914087,2211840,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_6_58j10 n1047_6_59j10
private theorem n1047_4_14j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_5_28j7 n1047_5_29j7
private theorem n1047_4_14j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_5_28j8 n1047_5_29j8
private theorem n1047_4_14j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨21167,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_5_28j10 n1047_5_29j10
private theorem n1047_6_60j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨36583019,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_6_60v (by simp) n1047_6_60t10
private theorem n1047_7_120j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨58527691,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_120v (by simp) n1047_7_120t7
private theorem n1047_7_120j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨58527691,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_120v (by simp) n1047_7_120t8
private theorem n1047_7_121j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨58527691,141557760,by decide,by decide⟩ : ℚ) (⟨36583019,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_121v (by simp) n1047_7_121t7
private theorem n1047_7_121j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨58527691,141557760,by decide,by decide⟩ : ℚ) (⟨36583019,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_121v (by simp) n1047_7_121t8
private theorem n1047_6_60j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨36583019,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_7_120j7 n1047_7_121j7
private theorem n1047_6_60j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨36583019,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_7_120j8 n1047_7_121j8
private theorem n1047_7_122j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36583019,88473600,by decide,by decide⟩ : ℚ) (⟨10840359,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_122v (by simp) n1047_7_122t7
private theorem n1047_7_122j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36583019,88473600,by decide,by decide⟩ : ℚ) (⟨10840359,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_122v (by simp) n1047_7_122t8
private theorem n1047_7_122j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36583019,88473600,by decide,by decide⟩ : ℚ) (⟨10840359,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_122v (by simp) n1047_7_122t10
private theorem n1047_7_123j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨10840359,26214400,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_123v (by simp) n1047_7_123t7
private theorem n1047_7_123j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨10840359,26214400,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_123v (by simp) n1047_7_123t8
private theorem n1047_7_123j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨10840359,26214400,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_123v (by simp) n1047_7_123t10
private theorem n1047_6_61j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36583019,88473600,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_7_122j7 n1047_7_123j7
private theorem n1047_6_61j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36583019,88473600,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_7_122j8 n1047_7_123j8
private theorem n1047_6_61j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨36583019,88473600,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_7_122j10 n1047_7_123j10
private theorem n1047_5_30j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_6_60j7 n1047_6_61j7
private theorem n1047_5_30j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_6_60j8 n1047_6_61j8
private theorem n1047_5_30j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨4573673,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_6_60j10 n1047_6_61j10
private theorem n1047_7_124j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨292740283,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_124v (by simp) n1047_7_124t7
private theorem n1047_7_124j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨292740283,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_124v (by simp) n1047_7_124t8
private theorem n1047_7_124j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨292740283,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_124v (by simp) n1047_7_124t10
private theorem n1047_7_125j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292740283,707788800,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_7_125v (by simp) n1047_7_125t10
private theorem n1047_8_250j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292740283,707788800,by decide,by decide⟩ : ℚ) (⟨2342022589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_250v (by simp) n1047_8_250t7
private theorem n1047_8_250j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292740283,707788800,by decide,by decide⟩ : ℚ) (⟨2342022589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_250v (by simp) n1047_8_250t8
private theorem n1047_8_251j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2342022589,5662310400,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_251v (by simp) n1047_8_251t7
private theorem n1047_8_251j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2342022589,5662310400,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_251v (by simp) n1047_8_251t8
private theorem n1047_7_125j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292740283,707788800,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_8_250j7 n1047_8_251j7
private theorem n1047_7_125j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292740283,707788800,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_8_250j8 n1047_8_251j8
private theorem n1047_6_62j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_7_124j7 n1047_7_125j7
private theorem n1047_6_62j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_7_124j8 n1047_7_125j8
private theorem n1047_6_62j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨271079,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_7_124j10 n1047_7_125j10
private theorem n1047_8_252j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨2342222171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_252v (by simp) n1047_8_252t7
private theorem n1047_8_252j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨2342222171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_252v (by simp) n1047_8_252t8
private theorem n1047_8_252j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨2342222171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_252v (by simp) n1047_8_252t10
private theorem n1047_8_253j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2342222171,5662310400,by decide,by decide⟩ : ℚ) (⟨292790177,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_253v (by simp) n1047_8_253t7
private theorem n1047_8_253j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2342222171,5662310400,by decide,by decide⟩ : ℚ) (⟨292790177,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_253v (by simp) n1047_8_253t8
private theorem n1047_8_253j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2342222171,5662310400,by decide,by decide⟩ : ℚ) (⟨292790177,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_8_253v (by simp) n1047_8_253t10
private theorem n1047_7_126j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨292790177,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_8_252j7 n1047_8_253j7
private theorem n1047_7_126j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨292790177,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_8_252j8 n1047_8_253j8
private theorem n1047_7_126j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨292790177,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_8_252j10 n1047_8_253j10
private theorem n1047_9_508j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨3747793439,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_508v (by simp) n1047_9_508t7
private theorem n1047_9_508j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨3747793439,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_508v (by simp) n1047_9_508t8
private theorem n1047_9_508j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨3747793439,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_508v (by simp) n1047_9_508t10
private theorem n1047_9_509j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨3747793439,9059696640,by decide,by decide⟩ : ℚ) (⟨86756307,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_509v (by simp) n1047_9_509t7
private theorem n1047_9_509j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨3747793439,9059696640,by decide,by decide⟩ : ℚ) (⟨86756307,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_509v (by simp) n1047_9_509t8
private theorem n1047_9_509j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨3747793439,9059696640,by decide,by decide⟩ : ℚ) (⟨86756307,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_509v (by simp) n1047_9_509t10
private theorem n1047_8_254j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨86756307,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_9_508j7 n1047_9_509j7
private theorem n1047_8_254j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨86756307,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_9_508j8 n1047_9_509j8
private theorem n1047_8_254j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨86756307,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_9_508j10 n1047_9_509j10
private theorem n1047_9_510j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨86756307,209715200,by decide,by decide⟩ : ℚ) (⟨18739756673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_510v (by simp) n1047_9_510t7
private theorem n1047_9_510j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨86756307,209715200,by decide,by decide⟩ : ℚ) (⟨18739756673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_510v (by simp) n1047_9_510t8
private theorem n1047_9_510j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨86756307,209715200,by decide,by decide⟩ : ℚ) (⟨18739756673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_510v (by simp) n1047_9_510t10
private theorem n1047_9_511j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨18739756673,45298483200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_511v (by simp) n1047_9_511t7
private theorem n1047_9_511j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨18739756673,45298483200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_511v (by simp) n1047_9_511t8
private theorem n1047_9_511j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨18739756673,45298483200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1047_9_511v (by simp) n1047_9_511t10
private theorem n1047_8_255j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨86756307,209715200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_9_510j7 n1047_9_511j7
private theorem n1047_8_255j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨86756307,209715200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_9_510j8 n1047_9_511j8
private theorem n1047_8_255j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨86756307,209715200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_9_510j10 n1047_9_511j10
private theorem n1047_7_127j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_8_254j7 n1047_8_255j7
private theorem n1047_7_127j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_8_254j8 n1047_8_255j8
private theorem n1047_7_127j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨292790177,707788800,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_8_254j10 n1047_8_255j10
private theorem n1047_6_63j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_7_126j7 n1047_7_127j7
private theorem n1047_6_63j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_7_126j8 n1047_7_127j8
private theorem n1047_6_63j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨271079,655360,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_7_126j10 n1047_7_127j10
private theorem n1047_5_31j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_6_62j7 n1047_6_63j7
private theorem n1047_5_31j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_6_62j8 n1047_6_63j8
private theorem n1047_5_31j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨4573673,11059200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_6_62j10 n1047_6_63j10
private theorem n1047_4_15j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_5_30j7 n1047_5_31j7
private theorem n1047_4_15j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_5_30j8 n1047_5_31j8
private theorem n1047_4_15j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨21167,51200,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_5_30j10 n1047_5_31j10
private theorem n1047_3_7j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_4_14j7 n1047_4_15j7
private theorem n1047_3_7j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_4_14j8 n1047_4_15j8
private theorem n1047_3_7j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨71387,172800,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_4_14j10 n1047_4_15j10
private theorem n1047_2_3j5 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1047_3_6j5 n1047_3_7j5
private theorem n1047_2_3j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_3_6j7 n1047_3_7j7
private theorem n1047_2_3j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_3_6j8 n1047_3_7j8
private theorem n1047_2_3j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨33,80,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_3_6j10 n1047_3_7j10
private theorem n1047_1_1j5 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1047_2_2j5 n1047_2_3j5
private theorem n1047_1_1j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_2_2j7 n1047_2_3j7
private theorem n1047_1_1j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_2_2j8 n1047_2_3j8
private theorem n1047_1_1j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨2221,5400,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_2_2j10 n1047_2_3j10
private theorem n1047_0_0j5 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1047_1_0j5 n1047_1_1j5
private theorem n1047_0_0j6 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1047_1_0j6 n1047_1_1j6
private theorem n1047_0_0j7 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1047_1_0j7 n1047_1_1j7
private theorem n1047_0_0j8 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1047_1_0j8 n1047_1_1j8
private theorem n1047_0_0j10 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1047_1_0j10 n1047_1_1j10
private theorem n1047_0_0j4 : SpanFeatureComponent (atomOwner ⟨1047,by decide⟩) 82 (⟨41,100,by decide,by decide⟩ : ℚ) (⟨1117,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion89.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1047_valid endpointValue1048_valid endpointPass1047_4
theorem atomReplay1047 : Numerics.SpanFeatureBounds (atomOwner ⟨1047,by decide⟩) (atomSpan ⟨1047,by decide⟩) (atomLeft ⟨1047,by decide⟩) (atomRight ⟨1047,by decide⟩) := by
  have hs : atomSpan ⟨1047,by decide⟩ = 82 := by decide +kernel
  have hl : atomLeft ⟨1047,by decide⟩ = (⟨41,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1047,by decide⟩ = (⟨1117,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1047_0_0j0
  · exact n1047_0_0j1
  · exact n1047_0_0j2
  · exact n1047_0_0j3
  · exact n1047_0_0j4
  · exact n1047_0_0j5
  · exact n1047_0_0j6
  · exact n1047_0_0j7
  · exact n1047_0_0j8
  · exact n1047_0_0j9
  · exact n1047_0_0j10
private theorem n1048_0_0j0 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_0_0v (by simp) n1048_0_0t0
private theorem n1048_0_0j1 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_0_0v (by simp) n1048_0_0t1
private theorem n1048_0_0j2 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_0_0v (by simp) n1048_0_0t2
private theorem n1048_0_0j3 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_0_0v (by simp) n1048_0_0t3
private theorem n1048_0_0j5 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_0_0v (by simp) n1048_0_0t5
private theorem n1048_0_0j6 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes82) n1048_0_0v (fun _ => activeSpan82) n1048_0_0t6
private theorem n1048_0_0j9 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_0_0v (by simp) n1048_0_0t9
private theorem n1048_8_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨694094189,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_0v (by simp) n1048_8_0t7
private theorem n1048_8_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨694094189,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_0v (by simp) n1048_8_0t8
private theorem n1048_8_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨694094189,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_0v (by simp) n1048_8_0t10
private theorem n1048_8_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨694094189,1677721600,by decide,by decide⟩ : ℚ) (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_1v (by simp) n1048_8_1t7
private theorem n1048_8_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨694094189,1677721600,by decide,by decide⟩ : ℚ) (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_1v (by simp) n1048_8_1t8
private theorem n1048_8_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨694094189,1677721600,by decide,by decide⟩ : ℚ) (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_1v (by simp) n1048_8_1t10
private theorem n1048_7_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_8_0j7 n1048_8_1j7
private theorem n1048_7_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_8_0j8 n1048_8_1j8
private theorem n1048_7_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_8_0j10 n1048_8_1j10
private theorem n1048_8_2j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) (⟨18741326437,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_2v (by simp) n1048_8_2t7
private theorem n1048_8_2j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) (⟨18741326437,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_2v (by simp) n1048_8_2t8
private theorem n1048_8_2j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) (⟨18741326437,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_2v (by simp) n1048_8_2t10
private theorem n1048_8_3j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨18741326437,45298483200,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_3v (by simp) n1048_8_3t7
private theorem n1048_8_3j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨18741326437,45298483200,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_3v (by simp) n1048_8_3t8
private theorem n1048_8_3j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨18741326437,45298483200,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_8_3v (by simp) n1048_8_3t10
private theorem n1048_7_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_8_2j7 n1048_8_3j7
private theorem n1048_7_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_8_2j8 n1048_8_3j8
private theorem n1048_7_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨468523379,1132462080,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_8_2j10 n1048_8_3j10
private theorem n1048_6_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_7_0j7 n1048_7_1j7
private theorem n1048_6_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_7_0j8 n1048_7_1j8
private theorem n1048_6_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨10845901,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_7_0j10 n1048_7_1j10
private theorem n1048_7_2j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10845901,26214400,by decide,by decide⟩ : ℚ) (⟨2342811941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_2v (by simp) n1048_7_2t7
private theorem n1048_7_2j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10845901,26214400,by decide,by decide⟩ : ℚ) (⟨2342811941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_2v (by simp) n1048_7_2t8
private theorem n1048_7_2j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10845901,26214400,by decide,by decide⟩ : ℚ) (⟨2342811941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_2v (by simp) n1048_7_2t10
private theorem n1048_7_3j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2342811941,5662310400,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_3v (by simp) n1048_7_3t7
private theorem n1048_7_3j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2342811941,5662310400,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_3v (by simp) n1048_7_3t8
private theorem n1048_7_3j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2342811941,5662310400,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_3v (by simp) n1048_7_3t10
private theorem n1048_6_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10845901,26214400,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_7_2j7 n1048_7_3j7
private theorem n1048_6_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10845901,26214400,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_7_2j8 n1048_7_3j8
private theorem n1048_6_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10845901,26214400,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_7_2j10 n1048_7_3j10
private theorem n1048_5_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_6_0j7 n1048_6_1j7
private theorem n1048_5_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_6_0j8 n1048_6_1j8
private theorem n1048_5_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨36607951,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_6_0j10 n1048_6_1j10
private theorem n1048_6_2j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨58577537,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_2v (by simp) n1048_6_2t10
private theorem n1048_7_4j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨86777977,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_4v (by simp) n1048_7_4t7
private theorem n1048_7_4j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨86777977,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_4v (by simp) n1048_7_4t8
private theorem n1048_7_5j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨86777977,209715200,by decide,by decide⟩ : ℚ) (⟨58577537,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_5v (by simp) n1048_7_5t7
private theorem n1048_7_5j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨86777977,209715200,by decide,by decide⟩ : ℚ) (⟨58577537,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_7_5v (by simp) n1048_7_5t8
private theorem n1048_6_2j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨58577537,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_7_4j7 n1048_7_5j7
private theorem n1048_6_2j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨58577537,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_7_4j8 n1048_7_5j8
private theorem n1048_6_3j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨58577537,141557760,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_3v (by simp) n1048_6_3t7
private theorem n1048_6_3j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨58577537,141557760,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_3v (by simp) n1048_6_3t8
private theorem n1048_6_3j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨58577537,141557760,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_3v (by simp) n1048_6_3t10
private theorem n1048_5_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_6_2j7 n1048_6_3j7
private theorem n1048_5_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_6_2j8 n1048_6_3j8
private theorem n1048_5_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36607951,88473600,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_6_2j10 n1048_6_3j10
private theorem n1048_4_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_5_0j7 n1048_5_1j7
private theorem n1048_4_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_5_0j8 n1048_5_1j8
private theorem n1048_4_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨169509,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_5_0j10 n1048_5_1j10
private theorem n1048_6_4j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨292935203,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_4v (by simp) n1048_6_4t7
private theorem n1048_6_4j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨292935203,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_4v (by simp) n1048_6_4t8
private theorem n1048_6_4j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨292935203,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_4v (by simp) n1048_6_4t10
private theorem n1048_6_5j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨292935203,707788800,by decide,by decide⟩ : ℚ) (⟨36619829,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_5v (by simp) n1048_6_5t7
private theorem n1048_6_5j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨292935203,707788800,by decide,by decide⟩ : ℚ) (⟨36619829,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_5v (by simp) n1048_6_5t8
private theorem n1048_6_5j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨292935203,707788800,by decide,by decide⟩ : ℚ) (⟨36619829,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_5v (by simp) n1048_6_5t10
private theorem n1048_5_2j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨36619829,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_6_4j7 n1048_6_5j7
private theorem n1048_5_2j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨36619829,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_6_4j8 n1048_6_5j8
private theorem n1048_5_2j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨36619829,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_6_4j10 n1048_6_5j10
private theorem n1048_5_3j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36619829,88473600,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_3v (by simp) n1048_5_3t10
private theorem n1048_6_6j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36619829,88473600,by decide,by decide⟩ : ℚ) (⟨10851179,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_6v (by simp) n1048_6_6t7
private theorem n1048_6_6j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36619829,88473600,by decide,by decide⟩ : ℚ) (⟨10851179,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_6v (by simp) n1048_6_6t8
private theorem n1048_6_7j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10851179,26214400,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_7v (by simp) n1048_6_7t7
private theorem n1048_6_7j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨10851179,26214400,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_6_7v (by simp) n1048_6_7t8
private theorem n1048_5_3j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36619829,88473600,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_6_6j7 n1048_6_7j7
private theorem n1048_5_3j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36619829,88473600,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_6_6j8 n1048_6_7j8
private theorem n1048_4_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_5_2j7 n1048_5_3j7
private theorem n1048_4_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_5_2j8 n1048_5_3j8
private theorem n1048_4_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨169509,409600,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_5_2j10 n1048_5_3j10
private theorem n1048_3_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_4_0j7 n1048_4_1j7
private theorem n1048_3_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_4_0j8 n1048_4_1j8
private theorem n1048_3_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨22891,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_4_0j10 n1048_4_1j10
private theorem n1048_5_4j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨1356713,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_4v (by simp) n1048_5_4t7
private theorem n1048_5_4j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨1356713,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_4v (by simp) n1048_5_4t8
private theorem n1048_5_4j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨1356713,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_4v (by simp) n1048_5_4t10
private theorem n1048_5_5j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1356713,3276800,by decide,by decide⟩ : ℚ) (⟨4579597,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_5v (by simp) n1048_5_5t7
private theorem n1048_5_5j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1356713,3276800,by decide,by decide⟩ : ℚ) (⟨4579597,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_5v (by simp) n1048_5_5t8
private theorem n1048_5_5j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1356713,3276800,by decide,by decide⟩ : ℚ) (⟨4579597,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_5v (by simp) n1048_5_5t10
private theorem n1048_4_2j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨4579597,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_5_4j7 n1048_5_5j7
private theorem n1048_4_2j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨4579597,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_5_4j8 n1048_5_5j8
private theorem n1048_4_2j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨4579597,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_5_4j10 n1048_5_5j10
private theorem n1048_4_3j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨4579597,11059200,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_4_3v (by simp) n1048_4_3t10
private theorem n1048_5_6j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨4579597,11059200,by decide,by decide⟩ : ℚ) (⟨36642169,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_6v (by simp) n1048_5_6t7
private theorem n1048_5_6j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨4579597,11059200,by decide,by decide⟩ : ℚ) (⟨36642169,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_6v (by simp) n1048_5_6t8
private theorem n1048_5_7j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36642169,88473600,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_7v (by simp) n1048_5_7t7
private theorem n1048_5_7j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨36642169,88473600,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_5_7v (by simp) n1048_5_7t8
private theorem n1048_4_3j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨4579597,11059200,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_5_6j7 n1048_5_7j7
private theorem n1048_4_3j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨4579597,11059200,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_5_6j8 n1048_5_7j8
private theorem n1048_3_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_4_2j7 n1048_4_3j7
private theorem n1048_3_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_4_2j8 n1048_4_3j8
private theorem n1048_3_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨22891,55296,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_4_2j10 n1048_4_3j10
private theorem n1048_2_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_3_0j7 n1048_3_1j7
private theorem n1048_2_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_3_0j8 n1048_3_1j8
private theorem n1048_2_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨2651,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_3_0j10 n1048_3_1j10
private theorem n1048_3_2j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨572921,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_2v (by simp) n1048_3_2t10
private theorem n1048_4_4j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨4582187,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_4_4v (by simp) n1048_4_4t7
private theorem n1048_4_4j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨4582187,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_4_4v (by simp) n1048_4_4t8
private theorem n1048_4_5j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨4582187,11059200,by decide,by decide⟩ : ℚ) (⟨572921,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_4_5v (by simp) n1048_4_5t7
private theorem n1048_4_5j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨4582187,11059200,by decide,by decide⟩ : ℚ) (⟨572921,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_4_5v (by simp) n1048_4_5t8
private theorem n1048_3_2j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨572921,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_4_4j7 n1048_4_5j7
private theorem n1048_3_2j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨572921,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_4_4j8 n1048_4_5j8
private theorem n1048_3_3j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨572921,1382400,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_3v (by simp) n1048_3_3t7
private theorem n1048_3_3j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨572921,1382400,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_3v (by simp) n1048_3_3t8
private theorem n1048_3_3j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨572921,1382400,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_3v (by simp) n1048_3_3t10
private theorem n1048_2_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_3_2j7 n1048_3_3j7
private theorem n1048_2_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_3_2j8 n1048_3_3j8
private theorem n1048_2_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2651,6400,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_3_2j10 n1048_3_3j10
private theorem n1048_1_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_2_0j7 n1048_2_1j7
private theorem n1048_1_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_2_0j8 n1048_2_1j8
private theorem n1048_1_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨2239,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_2_0j10 n1048_2_1j10
private theorem n1048_1_1j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2239,5400,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_1_1v (by simp) n1048_1_1t10
private theorem n1048_3_4j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2239,5400,by decide,by decide⟩ : ℚ) (⟨21237,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_4v (by simp) n1048_3_4t7
private theorem n1048_3_4j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2239,5400,by decide,by decide⟩ : ℚ) (⟨21237,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_4v (by simp) n1048_3_4t8
private theorem n1048_3_5j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨21237,51200,by decide,by decide⟩ : ℚ) (⟨14339,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_5v (by simp) n1048_3_5t7
private theorem n1048_3_5j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨21237,51200,by decide,by decide⟩ : ℚ) (⟨14339,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_3_5v (by simp) n1048_3_5t8
private theorem n1048_2_2j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2239,5400,by decide,by decide⟩ : ℚ) (⟨14339,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_3_4j7 n1048_3_5j7
private theorem n1048_2_2j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2239,5400,by decide,by decide⟩ : ℚ) (⟨14339,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_3_4j8 n1048_3_5j8
private theorem n1048_2_3j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨14339,34560,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_2_3v (by simp) n1048_2_3t7
private theorem n1048_2_3j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨14339,34560,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1048_2_3v (by simp) n1048_2_3t8
private theorem n1048_1_1j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2239,5400,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_2_2j7 n1048_2_3j7
private theorem n1048_1_1j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨2239,5400,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_2_2j8 n1048_2_3j8
private theorem n1048_0_0j7 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1048_1_0j7 n1048_1_1j7
private theorem n1048_0_0j8 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1048_1_0j8 n1048_1_1j8
private theorem n1048_0_0j10 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1048_1_0j10 n1048_1_1j10
private theorem n1048_0_0j4 : SpanFeatureComponent (atomOwner ⟨1048,by decide⟩) 82 (⟨1117,2700,by decide,by decide⟩ : ℚ) (⟨83,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion89.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1048_valid endpointValue1049_valid endpointPass1048_4
theorem atomReplay1048 : Numerics.SpanFeatureBounds (atomOwner ⟨1048,by decide⟩) (atomSpan ⟨1048,by decide⟩) (atomLeft ⟨1048,by decide⟩) (atomRight ⟨1048,by decide⟩) := by
  have hs : atomSpan ⟨1048,by decide⟩ = 82 := by decide +kernel
  have hl : atomLeft ⟨1048,by decide⟩ = (⟨1117,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1048,by decide⟩ = (⟨83,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1048_0_0j0
  · exact n1048_0_0j1
  · exact n1048_0_0j2
  · exact n1048_0_0j3
  · exact n1048_0_0j4
  · exact n1048_0_0j5
  · exact n1048_0_0j6
  · exact n1048_0_0j7
  · exact n1048_0_0j8
  · exact n1048_0_0j9
  · exact n1048_0_0j10
private theorem n1049_0_0j0 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_0_0v (by simp) n1049_0_0t0
private theorem n1049_0_0j1 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_0_0v (by simp) n1049_0_0t1
private theorem n1049_0_0j2 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_0_0v (by simp) n1049_0_0t2
private theorem n1049_0_0j3 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_0_0v (by simp) n1049_0_0t3
private theorem n1049_0_0j9 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_0_0v (by simp) n1049_0_0t9
private theorem n1049_1_0j5 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_1_0v (by simp) n1049_1_0t5
private theorem n1049_1_0j6 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes83) n1049_1_0v (fun _ => activeSpan83) n1049_1_0t6
private theorem n1049_3_0j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21259,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_0v (by simp) n1049_3_0t7
private theorem n1049_3_0j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21259,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_0v (by simp) n1049_3_0t8
private theorem n1049_3_0j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21259,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_0v (by simp) n1049_3_0t10
private theorem n1049_3_1j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21259,51200,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_1v (by simp) n1049_3_1t10
private theorem n1049_4_2j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21259,51200,by decide,by decide⟩ : ℚ) (⟨170173,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_2v (by simp) n1049_4_2t7
private theorem n1049_4_2j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21259,51200,by decide,by decide⟩ : ℚ) (⟨170173,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_2v (by simp) n1049_4_2t8
private theorem n1049_4_3j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨170173,409600,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_3v (by simp) n1049_4_3t7
private theorem n1049_4_3j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨170173,409600,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_3v (by simp) n1049_4_3t8
private theorem n1049_3_1j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21259,51200,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_4_2j7 n1049_4_3j7
private theorem n1049_3_1j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21259,51200,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_4_2j8 n1049_4_3j8
private theorem n1049_2_0j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_3_0j7 n1049_3_1j7
private theorem n1049_2_0j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_3_0j8 n1049_3_1j8
private theorem n1049_2_0j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨2661,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_3_0j10 n1049_3_1j10
private theorem n1049_3_2j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨21329,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_2v (by simp) n1049_3_2t10
private theorem n1049_4_4j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨170459,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_4v (by simp) n1049_4_4t7
private theorem n1049_4_4j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨170459,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_4v (by simp) n1049_4_4t8
private theorem n1049_4_5j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨170459,409600,by decide,by decide⟩ : ℚ) (⟨21329,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_5v (by simp) n1049_4_5t7
private theorem n1049_4_5j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨170459,409600,by decide,by decide⟩ : ℚ) (⟨21329,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_5v (by simp) n1049_4_5t8
private theorem n1049_3_2j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨21329,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_4_4j7 n1049_4_5j7
private theorem n1049_3_2j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨21329,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_4_4j8 n1049_4_5j8
private theorem n1049_3_3j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21329,51200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_3v (by simp) n1049_3_3t10
private theorem n1049_4_6j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21329,51200,by decide,by decide⟩ : ℚ) (⟨170817,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_6v (by simp) n1049_4_6t7
private theorem n1049_4_6j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21329,51200,by decide,by decide⟩ : ℚ) (⟨170817,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_6v (by simp) n1049_4_6t8
private theorem n1049_4_7j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨170817,409600,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_7v (by simp) n1049_4_7t7
private theorem n1049_4_7j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨170817,409600,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_7v (by simp) n1049_4_7t8
private theorem n1049_3_3j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21329,51200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_4_6j7 n1049_4_7j7
private theorem n1049_3_3j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21329,51200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_4_6j8 n1049_4_7j8
private theorem n1049_2_1j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_3_2j7 n1049_3_3j7
private theorem n1049_2_1j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_3_2j8 n1049_3_3j8
private theorem n1049_2_1j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2661,6400,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_3_2j10 n1049_3_3j10
private theorem n1049_1_0j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_2_0j7 n1049_2_1j7
private theorem n1049_1_0j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_2_0j8 n1049_2_1j8
private theorem n1049_1_0j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨167,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_2_0j10 n1049_2_1j10
private theorem n1049_2_2j5 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_2_2v (by simp) n1049_2_2t5
private theorem n1049_2_2j6 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes83) n1049_2_2v (fun _ => activeSpan83) n1049_2_2t6
private theorem n1049_4_8j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨171199,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_8v (by simp) n1049_4_8t7
private theorem n1049_4_8j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨171199,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_8v (by simp) n1049_4_8t8
private theorem n1049_4_8j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨171199,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_8v (by simp) n1049_4_8t10
private theorem n1049_4_9j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171199,409600,by decide,by decide⟩ : ℚ) (⟨21423,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_9v (by simp) n1049_4_9t7
private theorem n1049_4_9j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171199,409600,by decide,by decide⟩ : ℚ) (⟨21423,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_9v (by simp) n1049_4_9t8
private theorem n1049_4_9j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171199,409600,by decide,by decide⟩ : ℚ) (⟨21423,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_9v (by simp) n1049_4_9t10
private theorem n1049_3_4j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21423,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_4_8j7 n1049_4_9j7
private theorem n1049_3_4j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21423,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_4_8j8 n1049_4_9j8
private theorem n1049_3_4j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21423,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_4_8j10 n1049_4_9j10
private theorem n1049_4_10j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨171557,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_4_10v (by simp) n1049_4_10t10
private theorem n1049_5_20j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨1371779,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_20v (by simp) n1049_5_20t7
private theorem n1049_5_20j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨1371779,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_20v (by simp) n1049_5_20t8
private theorem n1049_5_21j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1371779,3276800,by decide,by decide⟩ : ℚ) (⟨171557,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_21v (by simp) n1049_5_21t7
private theorem n1049_5_21j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1371779,3276800,by decide,by decide⟩ : ℚ) (⟨171557,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_21v (by simp) n1049_5_21t8
private theorem n1049_4_10j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨171557,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_5_20j7 n1049_5_21j7
private theorem n1049_4_10j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨171557,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_5_20j8 n1049_5_21j8
private theorem n1049_5_22j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171557,409600,by decide,by decide⟩ : ℚ) (⟨1373097,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_22v (by simp) n1049_5_22t7
private theorem n1049_5_22j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171557,409600,by decide,by decide⟩ : ℚ) (⟨1373097,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_22v (by simp) n1049_5_22t8
private theorem n1049_5_22j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171557,409600,by decide,by decide⟩ : ℚ) (⟨1373097,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_22v (by simp) n1049_5_22t10
private theorem n1049_5_23j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1373097,3276800,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_23v (by simp) n1049_5_23t7
private theorem n1049_5_23j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1373097,3276800,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_23v (by simp) n1049_5_23t8
private theorem n1049_5_23j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1373097,3276800,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_23v (by simp) n1049_5_23t10
private theorem n1049_4_11j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171557,409600,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_5_22j7 n1049_5_23j7
private theorem n1049_4_11j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171557,409600,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_5_22j8 n1049_5_23j8
private theorem n1049_4_11j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171557,409600,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_5_22j10 n1049_5_23j10
private theorem n1049_3_5j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_4_10j7 n1049_4_11j7
private theorem n1049_3_5j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_4_10j8 n1049_4_11j8
private theorem n1049_3_5j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21423,51200,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_4_10j10 n1049_4_11j10
private theorem n1049_2_2j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_3_4j7 n1049_3_5j7
private theorem n1049_2_2j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_3_4j8 n1049_3_5j8
private theorem n1049_2_2j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨2683,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_3_4j10 n1049_3_5j10
private theorem n1049_2_3j6 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes83) n1049_2_3v (fun _ => activeSpan83) n1049_2_3t6
private theorem n1049_3_6j5 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_6v (by simp) n1049_3_6t5
private theorem n1049_5_24j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨1374247,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_24v (by simp) n1049_5_24t7
private theorem n1049_5_24j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨1374247,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_24v (by simp) n1049_5_24t8
private theorem n1049_5_24j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨1374247,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_24v (by simp) n1049_5_24t10
private theorem n1049_5_25j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1374247,3276800,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_25v (by simp) n1049_5_25t10
private theorem n1049_6_50j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1374247,3276800,by decide,by decide⟩ : ℚ) (⟨10996021,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_50v (by simp) n1049_6_50t7
private theorem n1049_6_50j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1374247,3276800,by decide,by decide⟩ : ℚ) (⟨10996021,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_50v (by simp) n1049_6_50t8
private theorem n1049_6_51j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨10996021,26214400,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_51v (by simp) n1049_6_51t7
private theorem n1049_6_51j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨10996021,26214400,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_51v (by simp) n1049_6_51t8
private theorem n1049_5_25j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1374247,3276800,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_6_50j7 n1049_6_51j7
private theorem n1049_5_25j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1374247,3276800,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_6_50j8 n1049_6_51j8
private theorem n1049_4_12j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_5_24j7 n1049_5_25j7
private theorem n1049_4_12j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_5_24j8 n1049_5_25j8
private theorem n1049_4_12j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨171843,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_5_24j10 n1049_5_25j10
private theorem n1049_5_26j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨1375181,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_5_26v (by simp) n1049_5_26t10
private theorem n1049_6_52j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨10999763,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_52v (by simp) n1049_6_52t7
private theorem n1049_6_52j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨10999763,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_52v (by simp) n1049_6_52t8
private theorem n1049_6_53j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨10999763,26214400,by decide,by decide⟩ : ℚ) (⟨1375181,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_53v (by simp) n1049_6_53t7
private theorem n1049_6_53j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨10999763,26214400,by decide,by decide⟩ : ℚ) (⟨1375181,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_53v (by simp) n1049_6_53t8
private theorem n1049_5_26j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨1375181,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_6_52j7 n1049_6_53j7
private theorem n1049_5_26j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨1375181,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_6_52j8 n1049_6_53j8
private theorem n1049_6_54j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375181,3276800,by decide,by decide⟩ : ℚ) (⟨11003001,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_54v (by simp) n1049_6_54t7
private theorem n1049_6_54j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375181,3276800,by decide,by decide⟩ : ℚ) (⟨11003001,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_54v (by simp) n1049_6_54t8
private theorem n1049_6_54j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375181,3276800,by decide,by decide⟩ : ℚ) (⟨11003001,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_54v (by simp) n1049_6_54t10
private theorem n1049_6_55j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11003001,26214400,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_55v (by simp) n1049_6_55t7
private theorem n1049_6_55j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11003001,26214400,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_55v (by simp) n1049_6_55t8
private theorem n1049_6_55j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11003001,26214400,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_55v (by simp) n1049_6_55t10
private theorem n1049_5_27j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375181,3276800,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_6_54j7 n1049_6_55j7
private theorem n1049_5_27j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375181,3276800,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_6_54j8 n1049_6_55j8
private theorem n1049_5_27j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375181,3276800,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_6_54j10 n1049_6_55j10
private theorem n1049_4_13j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_5_26j7 n1049_5_27j7
private theorem n1049_4_13j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_5_26j8 n1049_5_27j8
private theorem n1049_4_13j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨171843,409600,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_5_26j10 n1049_5_27j10
private theorem n1049_3_6j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_4_12j7 n1049_4_13j7
private theorem n1049_3_6j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_4_12j8 n1049_4_13j8
private theorem n1049_3_6j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21493,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_4_12j10 n1049_4_13j10
private theorem n1049_3_7j5 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_3_7v (by simp) n1049_3_7t5
private theorem n1049_6_56j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨11005687,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_56v (by simp) n1049_6_56t7
private theorem n1049_6_56j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨11005687,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_56v (by simp) n1049_6_56t8
private theorem n1049_6_56j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨11005687,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_56v (by simp) n1049_6_56t10
private theorem n1049_6_57j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11005687,26214400,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_57v (by simp) n1049_6_57t10
private theorem n1049_7_114j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11005687,26214400,by decide,by decide⟩ : ℚ) (⟨88050133,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_114v (by simp) n1049_7_114t7
private theorem n1049_7_114j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11005687,26214400,by decide,by decide⟩ : ℚ) (⟨88050133,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_114v (by simp) n1049_7_114t8
private theorem n1049_7_115j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88050133,209715200,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_115v (by simp) n1049_7_115t7
private theorem n1049_7_115j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88050133,209715200,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_115v (by simp) n1049_7_115t8
private theorem n1049_6_57j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11005687,26214400,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_7_114j7 n1049_7_115j7
private theorem n1049_6_57j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11005687,26214400,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_7_114j8 n1049_7_115j8
private theorem n1049_5_28j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_6_56j7 n1049_6_57j7
private theorem n1049_5_28j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_6_56j8 n1049_6_57j8
private theorem n1049_5_28j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨1375851,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_6_56j10 n1049_6_57j10
private theorem n1049_6_58j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨11007773,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_6_58v (by simp) n1049_6_58t10
private theorem n1049_7_116j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨88058483,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_116v (by simp) n1049_7_116t7
private theorem n1049_7_116j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨88058483,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_116v (by simp) n1049_7_116t8
private theorem n1049_7_117j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88058483,209715200,by decide,by decide⟩ : ℚ) (⟨11007773,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_117v (by simp) n1049_7_117t7
private theorem n1049_7_117j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88058483,209715200,by decide,by decide⟩ : ℚ) (⟨11007773,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_117v (by simp) n1049_7_117t8
private theorem n1049_6_58j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨11007773,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_7_116j7 n1049_7_117j7
private theorem n1049_6_58j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨11007773,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_7_116j8 n1049_7_117j8
private theorem n1049_7_118j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11007773,26214400,by decide,by decide⟩ : ℚ) (⟨88065561,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_118v (by simp) n1049_7_118t7
private theorem n1049_7_118j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11007773,26214400,by decide,by decide⟩ : ℚ) (⟨88065561,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_118v (by simp) n1049_7_118t8
private theorem n1049_7_118j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11007773,26214400,by decide,by decide⟩ : ℚ) (⟨88065561,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_118v (by simp) n1049_7_118t10
private theorem n1049_7_119j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88065561,209715200,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_119v (by simp) n1049_7_119t7
private theorem n1049_7_119j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88065561,209715200,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_119v (by simp) n1049_7_119t8
private theorem n1049_7_119j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88065561,209715200,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_119v (by simp) n1049_7_119t10
private theorem n1049_6_59j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11007773,26214400,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_7_118j7 n1049_7_119j7
private theorem n1049_6_59j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11007773,26214400,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_7_118j8 n1049_7_119j8
private theorem n1049_6_59j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11007773,26214400,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_7_118j10 n1049_7_119j10
private theorem n1049_5_29j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_6_58j7 n1049_6_59j7
private theorem n1049_5_29j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_6_58j8 n1049_6_59j8
private theorem n1049_5_29j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1375851,3276800,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_6_58j10 n1049_6_59j10
private theorem n1049_4_14j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_5_28j7 n1049_5_29j7
private theorem n1049_4_14j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_5_28j8 n1049_5_29j8
private theorem n1049_4_14j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨172009,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_5_28j10 n1049_5_29j10
private theorem n1049_7_120j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨88071319,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_120v (by simp) n1049_7_120t7
private theorem n1049_7_120j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨88071319,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_120v (by simp) n1049_7_120t8
private theorem n1049_7_120j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨88071319,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_120v (by simp) n1049_7_120t10
private theorem n1049_7_121j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88071319,209715200,by decide,by decide⟩ : ℚ) (⟨11009211,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_121v (by simp) n1049_7_121t8
private theorem n1049_7_121j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88071319,209715200,by decide,by decide⟩ : ℚ) (⟨11009211,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_121v (by simp) n1049_7_121t10
private theorem n1049_8_242j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88071319,209715200,by decide,by decide⟩ : ℚ) (⟨704580373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_242v (by simp) n1049_8_242t7
private theorem n1049_8_243j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704580373,1677721600,by decide,by decide⟩ : ℚ) (⟨11009211,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_243v (by simp) n1049_8_243t7
private theorem n1049_7_121j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88071319,209715200,by decide,by decide⟩ : ℚ) (⟨11009211,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_8_242j7 n1049_8_243j7
private theorem n1049_6_60j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨11009211,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_7_120j7 n1049_7_121j7
private theorem n1049_6_60j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨11009211,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_7_120j8 n1049_7_121j8
private theorem n1049_6_60j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨11009211,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_7_120j10 n1049_7_121j10
private theorem n1049_7_122j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨88075709,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_122v (by simp) n1049_7_122t10
private theorem n1049_8_244j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨704597939,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_244v (by simp) n1049_8_244t7
private theorem n1049_8_244j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨704597939,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_244v (by simp) n1049_8_244t8
private theorem n1049_8_245j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704597939,1677721600,by decide,by decide⟩ : ℚ) (⟨88075709,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_245v (by simp) n1049_8_245t7
private theorem n1049_8_245j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704597939,1677721600,by decide,by decide⟩ : ℚ) (⟨88075709,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_245v (by simp) n1049_8_245t8
private theorem n1049_7_122j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨88075709,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_8_244j7 n1049_8_245j7
private theorem n1049_7_122j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨88075709,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_8_244j8 n1049_8_245j8
private theorem n1049_8_246j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88075709,209715200,by decide,by decide⟩ : ℚ) (⟨704612697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_246v (by simp) n1049_8_246t7
private theorem n1049_8_246j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88075709,209715200,by decide,by decide⟩ : ℚ) (⟨704612697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_246v (by simp) n1049_8_246t8
private theorem n1049_8_246j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88075709,209715200,by decide,by decide⟩ : ℚ) (⟨704612697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_246v (by simp) n1049_8_246t10
private theorem n1049_8_247j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704612697,1677721600,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_247v (by simp) n1049_8_247t7
private theorem n1049_8_247j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704612697,1677721600,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_247v (by simp) n1049_8_247t8
private theorem n1049_8_247j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704612697,1677721600,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_247v (by simp) n1049_8_247t10
private theorem n1049_7_123j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88075709,209715200,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_8_246j7 n1049_8_247j7
private theorem n1049_7_123j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88075709,209715200,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_8_246j8 n1049_8_247j8
private theorem n1049_7_123j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88075709,209715200,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_8_246j10 n1049_8_247j10
private theorem n1049_6_61j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_7_122j7 n1049_7_123j7
private theorem n1049_6_61j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_7_122j8 n1049_7_123j8
private theorem n1049_6_61j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009211,26214400,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_7_122j10 n1049_7_123j10
private theorem n1049_5_30j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_6_60j7 n1049_6_61j7
private theorem n1049_5_30j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_6_60j8 n1049_6_61j8
private theorem n1049_5_30j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨1376209,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_6_60j10 n1049_6_61j10
private theorem n1049_8_248j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨704624599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_248v (by simp) n1049_8_248t7
private theorem n1049_8_248j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨704624599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_248v (by simp) n1049_8_248t8
private theorem n1049_8_248j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨704624599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_248v (by simp) n1049_8_248t10
private theorem n1049_8_249j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704624599,1677721600,by decide,by decide⟩ : ℚ) (⟨88078683,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_249v (by simp) n1049_8_249t8
private theorem n1049_8_249j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704624599,1677721600,by decide,by decide⟩ : ℚ) (⟨88078683,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_249v (by simp) n1049_8_249t10
private theorem n1049_9_498j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704624599,1677721600,by decide,by decide⟩ : ℚ) (⟨297264221,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_498v (by simp) n1049_9_498t7
private theorem n1049_9_499j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨297264221,707788800,by decide,by decide⟩ : ℚ) (⟨88078683,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_499v (by simp) n1049_9_499t7
private theorem n1049_8_249j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704624599,1677721600,by decide,by decide⟩ : ℚ) (⟨88078683,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_9_498j7 n1049_9_499j7
private theorem n1049_7_124j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨88078683,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_8_248j7 n1049_8_249j7
private theorem n1049_7_124j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨88078683,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_8_248j8 n1049_8_249j8
private theorem n1049_7_124j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨88078683,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_8_248j10 n1049_8_249j10
private theorem n1049_8_250j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88078683,209715200,by decide,by decide⟩ : ℚ) (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_250v (by simp) n1049_8_250t8
private theorem n1049_8_250j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88078683,209715200,by decide,by decide⟩ : ℚ) (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_250v (by simp) n1049_8_250t10
private theorem n1049_9_500j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88078683,209715200,by decide,by decide⟩ : ℚ) (⟨19025034929,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_500v (by simp) n1049_9_500t7
private theorem n1049_9_501j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025034929,45298483200,by decide,by decide⟩ : ℚ) (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_501v (by simp) n1049_9_501t7
private theorem n1049_8_250j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88078683,209715200,by decide,by decide⟩ : ℚ) (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_9_500j7 n1049_9_501j7
private theorem n1049_8_251j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_251v (by simp) n1049_8_251t8
private theorem n1049_9_502j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) (⟨2378142487,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_502v (by simp) n1049_9_502t7
private theorem n1049_9_502j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) (⟨2378142487,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_502v (by simp) n1049_9_502t10
private theorem n1049_9_503j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2378142487,5662310400,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_503v (by simp) n1049_9_503t7
private theorem n1049_9_503j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2378142487,5662310400,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_503v (by simp) n1049_9_503t10
private theorem n1049_8_251j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_9_502j7 n1049_9_503j7
private theorem n1049_8_251j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704633597,1677721600,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_9_502j10 n1049_9_503j10
private theorem n1049_7_125j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88078683,209715200,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_8_250j7 n1049_8_251j7
private theorem n1049_7_125j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88078683,209715200,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_8_250j8 n1049_8_251j8
private theorem n1049_7_125j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88078683,209715200,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_8_250j10 n1049_8_251j10
private theorem n1049_6_62j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_7_124j7 n1049_7_125j7
private theorem n1049_6_62j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_7_124j8 n1049_7_125j8
private theorem n1049_6_62j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨11009953,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_7_124j10 n1049_7_125j10
private theorem n1049_8_252j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_252v (by simp) n1049_8_252t8
private theorem n1049_9_504j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨19025224883,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_504v (by simp) n1049_9_504t7
private theorem n1049_9_504j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨19025224883,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_504v (by simp) n1049_9_504t10
private theorem n1049_9_505j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025224883,45298483200,by decide,by decide⟩ : ℚ) (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_505v (by simp) n1049_9_505t10
private theorem n1049_10_1010j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025224883,45298483200,by decide,by decide⟩ : ℚ) (⟨2378156093,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1010v (by simp) n1049_10_1010t7
private theorem n1049_10_1011j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2378156093,5662310400,by decide,by decide⟩ : ℚ) (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1011v (by simp) n1049_10_1011t7
private theorem n1049_9_505j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025224883,45298483200,by decide,by decide⟩ : ℚ) (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_10_1010j7 n1049_10_1011j7
private theorem n1049_8_252j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_9_504j7 n1049_9_505j7
private theorem n1049_8_252j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_9_504j10 n1049_9_505j10
private theorem n1049_8_253j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_253v (by simp) n1049_8_253t8
private theorem n1049_9_506j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) (⟨37158769,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_506v (by simp) n1049_9_506t7
private theorem n1049_9_506j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) (⟨37158769,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_506v (by simp) n1049_9_506t10
private theorem n1049_10_1014j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨37158769,88473600,by decide,by decide⟩ : ℚ) (⟨19025306839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1014v (by simp) n1049_10_1014t7
private theorem n1049_10_1014j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨37158769,88473600,by decide,by decide⟩ : ℚ) (⟨19025306839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1014v (by simp) n1049_10_1014t10
private theorem n1049_10_1015j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025306839,45298483200,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1015v (by simp) n1049_10_1015t7
private theorem n1049_10_1015j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025306839,45298483200,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1015v (by simp) n1049_10_1015t10
private theorem n1049_9_507j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨37158769,88473600,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_10_1014j7 n1049_10_1015j7
private theorem n1049_9_507j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨37158769,88473600,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_10_1014j10 n1049_10_1015j10
private theorem n1049_8_253j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_9_506j7 n1049_9_507j7
private theorem n1049_8_253j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704639643,1677721600,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_9_506j10 n1049_9_507j10
private theorem n1049_7_126j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_8_252j7 n1049_8_253j7
private theorem n1049_7_126j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_8_252j8 n1049_8_253j8
private theorem n1049_7_126j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨88080193,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_8_252j10 n1049_8_253j10
private theorem n1049_7_127j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88080193,209715200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_7_127v (by simp) n1049_7_127t8
private theorem n1049_9_508j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88080193,209715200,by decide,by decide⟩ : ℚ) (⟨19025334269,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_508v (by simp) n1049_9_508t7
private theorem n1049_9_508j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88080193,209715200,by decide,by decide⟩ : ℚ) (⟨19025334269,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_9_508v (by simp) n1049_9_508t10
private theorem n1049_10_1018j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025334269,45298483200,by decide,by decide⟩ : ℚ) (⟨297271009,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1018v (by simp) n1049_10_1018t7
private theorem n1049_10_1018j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025334269,45298483200,by decide,by decide⟩ : ℚ) (⟨297271009,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1018v (by simp) n1049_10_1018t10
private theorem n1049_10_1019j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨297271009,707788800,by decide,by decide⟩ : ℚ) (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1019v (by simp) n1049_10_1019t7
private theorem n1049_10_1019j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨297271009,707788800,by decide,by decide⟩ : ℚ) (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_10_1019v (by simp) n1049_10_1019t10
private theorem n1049_9_509j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025334269,45298483200,by decide,by decide⟩ : ℚ) (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_10_1018j7 n1049_10_1019j7
private theorem n1049_9_509j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨19025334269,45298483200,by decide,by decide⟩ : ℚ) (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_10_1018j10 n1049_10_1019j10
private theorem n1049_8_254j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88080193,209715200,by decide,by decide⟩ : ℚ) (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_9_508j7 n1049_9_509j7
private theorem n1049_8_254j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88080193,209715200,by decide,by decide⟩ : ℚ) (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_9_508j10 n1049_9_509j10
private theorem n1049_8_255j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_255v (by simp) n1049_8_255t7
private theorem n1049_8_255j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨704642689,1677721600,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1049_8_255v (by simp) n1049_8_255t10
private theorem n1049_7_127j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88080193,209715200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_8_254j7 n1049_8_255j7
private theorem n1049_7_127j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨88080193,209715200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_8_254j10 n1049_8_255j10
private theorem n1049_6_63j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_7_126j7 n1049_7_127j7
private theorem n1049_6_63j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_7_126j8 n1049_7_127j8
private theorem n1049_6_63j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨11009953,26214400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_7_126j10 n1049_7_127j10
private theorem n1049_5_31j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_6_62j7 n1049_6_63j7
private theorem n1049_5_31j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_6_62j8 n1049_6_63j8
private theorem n1049_5_31j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨1376209,3276800,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_6_62j10 n1049_6_63j10
private theorem n1049_4_15j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_5_30j7 n1049_5_31j7
private theorem n1049_4_15j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_5_30j8 n1049_5_31j8
private theorem n1049_4_15j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨172009,409600,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_5_30j10 n1049_5_31j10
private theorem n1049_3_7j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_4_14j7 n1049_4_15j7
private theorem n1049_3_7j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_4_14j8 n1049_4_15j8
private theorem n1049_3_7j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨21493,51200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_4_14j10 n1049_4_15j10
private theorem n1049_2_3j5 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1049_3_6j5 n1049_3_7j5
private theorem n1049_2_3j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_3_6j7 n1049_3_7j7
private theorem n1049_2_3j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_3_6j8 n1049_3_7j8
private theorem n1049_2_3j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨2683,6400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_3_6j10 n1049_3_7j10
private theorem n1049_1_1j5 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1049_2_2j5 n1049_2_3j5
private theorem n1049_1_1j6 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1049_2_2j6 n1049_2_3j6
private theorem n1049_1_1j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_2_2j7 n1049_2_3j7
private theorem n1049_1_1j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_2_2j8 n1049_2_3j8
private theorem n1049_1_1j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨167,400,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_2_2j10 n1049_2_3j10
private theorem n1049_0_0j5 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1049_1_0j5 n1049_1_1j5
private theorem n1049_0_0j6 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1049_1_0j6 n1049_1_1j6
private theorem n1049_0_0j7 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1049_1_0j7 n1049_1_1j7
private theorem n1049_0_0j8 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1049_1_0j8 n1049_1_1j8
private theorem n1049_0_0j10 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1049_1_0j10 n1049_1_1j10
private theorem n1049_0_0j4 : SpanFeatureComponent (atomOwner ⟨1049,by decide⟩) 83 (⟨83,200,by decide,by decide⟩ : ℚ) (⟨21,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion90.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1049_valid endpointValue1050_valid endpointPass1049_4
theorem atomReplay1049 : Numerics.SpanFeatureBounds (atomOwner ⟨1049,by decide⟩) (atomSpan ⟨1049,by decide⟩) (atomLeft ⟨1049,by decide⟩) (atomRight ⟨1049,by decide⟩) := by
  have hs : atomSpan ⟨1049,by decide⟩ = 83 := by decide +kernel
  have hl : atomLeft ⟨1049,by decide⟩ = (⟨83,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1049,by decide⟩ = (⟨21,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1049_0_0j0
  · exact n1049_0_0j1
  · exact n1049_0_0j2
  · exact n1049_0_0j3
  · exact n1049_0_0j4
  · exact n1049_0_0j5
  · exact n1049_0_0j6
  · exact n1049_0_0j7
  · exact n1049_0_0j8
  · exact n1049_0_0j9
  · exact n1049_0_0j10
private theorem n1050_0_0j0 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_0_0v (by simp) n1050_0_0t0
private theorem n1050_0_0j1 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_0_0v (by simp) n1050_0_0t1
private theorem n1050_0_0j2 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_0_0v (by simp) n1050_0_0t2
private theorem n1050_0_0j3 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_0_0v (by simp) n1050_0_0t3
private theorem n1050_0_0j5 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_0_0v (by simp) n1050_0_0t5
private theorem n1050_0_0j9 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_0_0v (by simp) n1050_0_0t9
private theorem n1050_3_0j6 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes84) n1050_3_0v (fun _ => activeSpan84) n1050_3_0t6
private theorem n1050_8_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨140928691,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_0v (by simp) n1050_8_0t8
private theorem n1050_9_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨3805072819,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_0v (by simp) n1050_9_0t7
private theorem n1050_9_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨3805072819,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_0v (by simp) n1050_9_0t10
private theorem n1050_9_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3805072819,9059696640,by decide,by decide⟩ : ℚ) (⟨140928691,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_1v (by simp) n1050_9_1t7
private theorem n1050_9_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3805072819,9059696640,by decide,by decide⟩ : ℚ) (⟨140928691,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_1v (by simp) n1050_9_1t10
private theorem n1050_8_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨140928691,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_9_0j7 n1050_9_1j7
private theorem n1050_8_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨140928691,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_9_0j10 n1050_9_1j10
private theorem n1050_9_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140928691,335544320,by decide,by decide⟩ : ℚ) (⟨297271583,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_2v (by simp) n1050_9_2t7
private theorem n1050_9_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140928691,335544320,by decide,by decide⟩ : ℚ) (⟨297271583,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_2v (by simp) n1050_9_2t8
private theorem n1050_9_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140928691,335544320,by decide,by decide⟩ : ℚ) (⟨297271583,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_2v (by simp) n1050_9_2t10
private theorem n1050_10_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨297271583,707788800,by decide,by decide⟩ : ℚ) (⟨19025391619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_6v (by simp) n1050_10_6t7
private theorem n1050_10_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨297271583,707788800,by decide,by decide⟩ : ℚ) (⟨19025391619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_6v (by simp) n1050_10_6t8
private theorem n1050_10_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨297271583,707788800,by decide,by decide⟩ : ℚ) (⟨19025391619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_6v (by simp) n1050_10_6t10
private theorem n1050_10_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025391619,45298483200,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_7v (by simp) n1050_10_7t7
private theorem n1050_10_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025391619,45298483200,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_7v (by simp) n1050_10_7t8
private theorem n1050_10_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025391619,45298483200,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_7v (by simp) n1050_10_7t10
private theorem n1050_9_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨297271583,707788800,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_10_6j7 n1050_10_7j7
private theorem n1050_9_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨297271583,707788800,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_10_6j8 n1050_10_7j8
private theorem n1050_9_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨297271583,707788800,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_10_6j10 n1050_10_7j10
private theorem n1050_8_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140928691,335544320,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_9_2j7 n1050_9_3j7
private theorem n1050_8_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140928691,335544320,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_9_2j8 n1050_9_3j8
private theorem n1050_8_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140928691,335544320,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_9_2j10 n1050_9_3j10
private theorem n1050_7_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_8_0j7 n1050_8_1j7
private theorem n1050_7_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_8_0j8 n1050_8_1j8
private theorem n1050_7_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨3523223,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_8_0j10 n1050_8_1j10
private theorem n1050_9_4j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_4v (by simp) n1050_9_4t7
private theorem n1050_9_4j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_4v (by simp) n1050_9_4t8
private theorem n1050_9_4j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_4v (by simp) n1050_9_4t10
private theorem n1050_10_10j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) (⟨7431811,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_10v (by simp) n1050_10_10t7
private theorem n1050_10_10j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) (⟨7431811,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_10v (by simp) n1050_10_10t8
private theorem n1050_10_10j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) (⟨7431811,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_10v (by simp) n1050_10_10t10
private theorem n1050_10_11j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨7431811,17694720,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_11v (by simp) n1050_10_11t7
private theorem n1050_10_11j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨7431811,17694720,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_11v (by simp) n1050_10_11t8
private theorem n1050_10_11j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨7431811,17694720,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_11v (by simp) n1050_10_11t10
private theorem n1050_9_5j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_10_10j7 n1050_10_11j7
private theorem n1050_9_5j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_10_10j8 n1050_10_11j8
private theorem n1050_9_5j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025419049,45298483200,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_10_10j10 n1050_10_11j10
private theorem n1050_8_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_9_4j7 n1050_9_5j7
private theorem n1050_8_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_9_4j8 n1050_9_5j8
private theorem n1050_8_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_9_4j10 n1050_9_5j10
private theorem n1050_9_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_6v (by simp) n1050_9_6t7
private theorem n1050_9_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_6v (by simp) n1050_9_6t8
private theorem n1050_9_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_6v (by simp) n1050_9_6t10
private theorem n1050_9_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_7v (by simp) n1050_9_7t10
private theorem n1050_10_14j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) (⟨3805100201,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_14v (by simp) n1050_10_14t7
private theorem n1050_10_14j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) (⟨3805100201,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_14v (by simp) n1050_10_14t8
private theorem n1050_10_15j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3805100201,9059696640,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_15v (by simp) n1050_10_15t7
private theorem n1050_10_15j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3805100201,9059696640,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_10_15v (by simp) n1050_10_15t8
private theorem n1050_9_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_10_14j7 n1050_10_15j7
private theorem n1050_9_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2378184643,5662310400,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_10_14j8 n1050_10_15j8
private theorem n1050_8_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_9_6j7 n1050_9_7j7
private theorem n1050_8_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_9_6j8 n1050_9_7j8
private theorem n1050_8_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704646501,1677721600,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_9_6j10 n1050_9_7j10
private theorem n1050_7_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_8_2j7 n1050_8_3j7
private theorem n1050_7_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_8_2j8 n1050_8_3j8
private theorem n1050_7_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3523223,8388608,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_8_2j10 n1050_8_3j10
private theorem n1050_6_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_7_0j7 n1050_7_1j7
private theorem n1050_6_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_7_0j8 n1050_7_1j8
private theorem n1050_6_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨11010143,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_7_0j10 n1050_7_1j10
private theorem n1050_9_8j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨3805111087,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_8v (by simp) n1050_9_8t7
private theorem n1050_9_8j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨3805111087,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_8v (by simp) n1050_9_8t8
private theorem n1050_9_8j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨3805111087,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_8v (by simp) n1050_9_8t10
private theorem n1050_9_9j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3805111087,9059696640,by decide,by decide⟩ : ℚ) (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_9v (by simp) n1050_9_9t7
private theorem n1050_9_9j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3805111087,9059696640,by decide,by decide⟩ : ℚ) (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_9v (by simp) n1050_9_9t8
private theorem n1050_9_9j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨3805111087,9059696640,by decide,by decide⟩ : ℚ) (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_9v (by simp) n1050_9_9t10
private theorem n1050_8_4j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_9_8j7 n1050_9_9j7
private theorem n1050_8_4j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_9_8j8 n1050_9_9j8
private theorem n1050_8_4j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_9_8j10 n1050_9_9j10
private theorem n1050_8_5j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_5v (by simp) n1050_8_5t10
private theorem n1050_9_10j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) (⟨928987,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_10v (by simp) n1050_9_10t7
private theorem n1050_9_10j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) (⟨928987,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_10v (by simp) n1050_9_10t8
private theorem n1050_9_11j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨928987,2211840,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_11v (by simp) n1050_9_11t7
private theorem n1050_9_11j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨928987,2211840,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_11v (by simp) n1050_9_11t8
private theorem n1050_8_5j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_9_10j7 n1050_9_11j7
private theorem n1050_8_5j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704652547,1677721600,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_9_10j8 n1050_9_11j8
private theorem n1050_7_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_8_4j7 n1050_8_5j7
private theorem n1050_7_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_8_4j8 n1050_8_5j8
private theorem n1050_7_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨17616417,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_8_4j10 n1050_8_5j10
private theorem n1050_8_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨140932309,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_6v (by simp) n1050_8_6t10
private theorem n1050_9_12j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨19025771957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_12v (by simp) n1050_9_12t7
private theorem n1050_9_12j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨19025771957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_12v (by simp) n1050_9_12t8
private theorem n1050_9_13j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025771957,45298483200,by decide,by decide⟩ : ℚ) (⟨140932309,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_13v (by simp) n1050_9_13t7
private theorem n1050_9_13j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨19025771957,45298483200,by decide,by decide⟩ : ℚ) (⟨140932309,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_9_13v (by simp) n1050_9_13t8
private theorem n1050_8_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨140932309,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_9_12j7 n1050_9_13j7
private theorem n1050_8_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨140932309,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_9_12j8 n1050_9_13j8
private theorem n1050_8_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140932309,335544320,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_7v (by simp) n1050_8_7t7
private theorem n1050_8_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140932309,335544320,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_7v (by simp) n1050_8_7t8
private theorem n1050_8_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140932309,335544320,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_7v (by simp) n1050_8_7t10
private theorem n1050_7_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_8_6j7 n1050_8_7j7
private theorem n1050_7_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_8_6j8 n1050_8_7j8
private theorem n1050_7_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17616417,41943040,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_8_6j10 n1050_8_7j10
private theorem n1050_6_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_7_2j7 n1050_7_3j7
private theorem n1050_6_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_7_2j8 n1050_7_3j8
private theorem n1050_6_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11010143,26214400,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_7_2j10 n1050_7_3j10
private theorem n1050_5_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_6_0j7 n1050_6_1j7
private theorem n1050_5_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_6_0j8 n1050_6_1j8
private theorem n1050_5_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨1376303,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_6_0j10 n1050_6_1j10
private theorem n1050_8_8j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨704673447,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_8v (by simp) n1050_8_8t7
private theorem n1050_8_8j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨704673447,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_8v (by simp) n1050_8_8t8
private theorem n1050_8_8j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨704673447,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_8v (by simp) n1050_8_8t10
private theorem n1050_8_9j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704673447,1677721600,by decide,by decide⟩ : ℚ) (⟨88085059,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_9v (by simp) n1050_8_9t7
private theorem n1050_8_9j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704673447,1677721600,by decide,by decide⟩ : ℚ) (⟨88085059,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_9v (by simp) n1050_8_9t8
private theorem n1050_8_9j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704673447,1677721600,by decide,by decide⟩ : ℚ) (⟨88085059,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_9v (by simp) n1050_8_9t10
private theorem n1050_7_4j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨88085059,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_8_8j7 n1050_8_9j7
private theorem n1050_7_4j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨88085059,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_8_8j8 n1050_8_9j8
private theorem n1050_7_4j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨88085059,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_8_8j10 n1050_8_9j10
private theorem n1050_7_5j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88085059,209715200,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_5v (by simp) n1050_7_5t10
private theorem n1050_8_10j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88085059,209715200,by decide,by decide⟩ : ℚ) (⟨140937641,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_10v (by simp) n1050_8_10t7
private theorem n1050_8_10j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88085059,209715200,by decide,by decide⟩ : ℚ) (⟨140937641,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_10v (by simp) n1050_8_10t8
private theorem n1050_8_11j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140937641,335544320,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_11v (by simp) n1050_8_11t7
private theorem n1050_8_11j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨140937641,335544320,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_11v (by simp) n1050_8_11t8
private theorem n1050_7_5j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88085059,209715200,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_8_10j7 n1050_8_11j7
private theorem n1050_7_5j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88085059,209715200,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_8_10j8 n1050_8_11j8
private theorem n1050_6_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_7_4j7 n1050_7_5j7
private theorem n1050_6_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_7_4j8 n1050_7_5j8
private theorem n1050_6_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨2202177,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_7_4j10 n1050_7_5j10
private theorem n1050_7_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨88089449,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_6v (by simp) n1050_7_6t10
private theorem n1050_8_12j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨704705771,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_12v (by simp) n1050_8_12t7
private theorem n1050_8_12j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨704705771,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_12v (by simp) n1050_8_12t8
private theorem n1050_8_13j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704705771,1677721600,by decide,by decide⟩ : ℚ) (⟨88089449,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_13v (by simp) n1050_8_13t7
private theorem n1050_8_13j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨704705771,1677721600,by decide,by decide⟩ : ℚ) (⟨88089449,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_8_13v (by simp) n1050_8_13t8
private theorem n1050_7_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨88089449,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_8_12j7 n1050_8_13j7
private theorem n1050_7_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨88089449,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_8_12j8 n1050_8_13j8
private theorem n1050_7_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88089449,209715200,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_7v (by simp) n1050_7_7t7
private theorem n1050_7_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88089449,209715200,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_7v (by simp) n1050_7_7t8
private theorem n1050_7_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88089449,209715200,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_7v (by simp) n1050_7_7t10
private theorem n1050_6_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_7_6j7 n1050_7_7j7
private theorem n1050_6_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_7_6j8 n1050_7_7j8
private theorem n1050_6_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2202177,5242880,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_7_6j10 n1050_7_7j10
private theorem n1050_5_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_6_2j7 n1050_6_3j7
private theorem n1050_5_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_6_2j8 n1050_6_3j8
private theorem n1050_5_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376303,3276800,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_6_2j10 n1050_6_3j10
private theorem n1050_4_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_5_0j7 n1050_5_1j7
private theorem n1050_4_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_5_0j8 n1050_5_1j8
private theorem n1050_4_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨34411,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_5_0j10 n1050_5_1j10
private theorem n1050_7_8j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨88095207,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_8v (by simp) n1050_7_8t7
private theorem n1050_7_8j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨88095207,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_8v (by simp) n1050_7_8t8
private theorem n1050_7_8j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨88095207,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_8v (by simp) n1050_7_8t10
private theorem n1050_7_9j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88095207,209715200,by decide,by decide⟩ : ℚ) (⟨11012323,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_9v (by simp) n1050_7_9t7
private theorem n1050_7_9j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88095207,209715200,by decide,by decide⟩ : ℚ) (⟨11012323,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_9v (by simp) n1050_7_9t8
private theorem n1050_7_9j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨88095207,209715200,by decide,by decide⟩ : ℚ) (⟨11012323,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_9v (by simp) n1050_7_9t10
private theorem n1050_6_4j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨11012323,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_7_8j7 n1050_7_9j7
private theorem n1050_6_4j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨11012323,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_7_8j8 n1050_7_9j8
private theorem n1050_6_4j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨11012323,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_7_8j10 n1050_7_9j10
private theorem n1050_6_5j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11012323,26214400,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_5v (by simp) n1050_6_5t10
private theorem n1050_7_10j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11012323,26214400,by decide,by decide⟩ : ℚ) (⟨17620457,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_10v (by simp) n1050_7_10t7
private theorem n1050_7_10j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11012323,26214400,by decide,by decide⟩ : ℚ) (⟨17620457,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_10v (by simp) n1050_7_10t8
private theorem n1050_7_11j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17620457,41943040,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_11v (by simp) n1050_7_11t7
private theorem n1050_7_11j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17620457,41943040,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_11v (by simp) n1050_7_11t8
private theorem n1050_6_5j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11012323,26214400,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_7_10j7 n1050_7_11j7
private theorem n1050_6_5j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11012323,26214400,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_7_10j8 n1050_7_11j8
private theorem n1050_5_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_6_4j7 n1050_6_5j7
private theorem n1050_5_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_6_4j8 n1050_6_5j8
private theorem n1050_5_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨1376661,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_6_4j10 n1050_6_5j10
private theorem n1050_6_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨11014409,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_6v (by simp) n1050_6_6t10
private theorem n1050_7_12j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨17622127,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_12v (by simp) n1050_7_12t7
private theorem n1050_7_12j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨17622127,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_12v (by simp) n1050_7_12t8
private theorem n1050_7_13j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17622127,41943040,by decide,by decide⟩ : ℚ) (⟨11014409,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_13v (by simp) n1050_7_13t7
private theorem n1050_7_13j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨17622127,41943040,by decide,by decide⟩ : ℚ) (⟨11014409,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_7_13v (by simp) n1050_7_13t8
private theorem n1050_6_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨11014409,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_7_12j7 n1050_7_13j7
private theorem n1050_6_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨11014409,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_7_12j8 n1050_7_13j8
private theorem n1050_6_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11014409,26214400,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_7v (by simp) n1050_6_7t7
private theorem n1050_6_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11014409,26214400,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_7v (by simp) n1050_6_7t8
private theorem n1050_6_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11014409,26214400,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_7v (by simp) n1050_6_7t10
private theorem n1050_5_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_6_6j7 n1050_6_7j7
private theorem n1050_5_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_6_6j8 n1050_6_7j8
private theorem n1050_5_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1376661,3276800,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_6_6j10 n1050_6_7j10
private theorem n1050_4_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_5_2j7 n1050_5_3j7
private theorem n1050_4_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_5_2j8 n1050_5_3j8
private theorem n1050_4_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34411,81920,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_5_2j10 n1050_5_3j10
private theorem n1050_3_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_4_0j7 n1050_4_1j7
private theorem n1050_3_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_4_0j8 n1050_4_1j8
private theorem n1050_3_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨4303,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_4_0j10 n1050_4_1j10
private theorem n1050_3_1j6 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes84) n1050_3_1v (fun _ => activeSpan84) n1050_3_1t6
private theorem n1050_6_8j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨2203419,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_8v (by simp) n1050_6_8t7
private theorem n1050_6_8j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨2203419,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_8v (by simp) n1050_6_8t8
private theorem n1050_6_8j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨2203419,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_8v (by simp) n1050_6_8t10
private theorem n1050_6_9j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2203419,5242880,by decide,by decide⟩ : ℚ) (⟨1377331,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_9v (by simp) n1050_6_9t7
private theorem n1050_6_9j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2203419,5242880,by decide,by decide⟩ : ℚ) (⟨1377331,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_9v (by simp) n1050_6_9t8
private theorem n1050_6_9j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2203419,5242880,by decide,by decide⟩ : ℚ) (⟨1377331,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_9v (by simp) n1050_6_9t10
private theorem n1050_5_4j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨1377331,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_6_8j7 n1050_6_9j7
private theorem n1050_5_4j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨1377331,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_6_8j8 n1050_6_9j8
private theorem n1050_5_4j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨1377331,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_6_8j10 n1050_6_9j10
private theorem n1050_5_5j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1377331,3276800,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_5v (by simp) n1050_5_5t10
private theorem n1050_6_10j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1377331,3276800,by decide,by decide⟩ : ℚ) (⟨11020333,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_10v (by simp) n1050_6_10t7
private theorem n1050_6_10j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1377331,3276800,by decide,by decide⟩ : ℚ) (⟨11020333,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_10v (by simp) n1050_6_10t8
private theorem n1050_6_11j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11020333,26214400,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_11v (by simp) n1050_6_11t7
private theorem n1050_6_11j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨11020333,26214400,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_11v (by simp) n1050_6_11t8
private theorem n1050_5_5j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1377331,3276800,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_6_10j7 n1050_6_11j7
private theorem n1050_5_5j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1377331,3276800,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_6_10j8 n1050_6_11j8
private theorem n1050_4_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_5_4j7 n1050_5_5j7
private theorem n1050_4_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_5_4j8 n1050_5_5j8
private theorem n1050_4_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨172221,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_5_4j10 n1050_5_5j10
private theorem n1050_5_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨275653,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_6v (by simp) n1050_5_6t10
private theorem n1050_6_12j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨440963,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_12v (by simp) n1050_6_12t7
private theorem n1050_6_12j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨440963,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_12v (by simp) n1050_6_12t8
private theorem n1050_6_13j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨440963,1048576,by decide,by decide⟩ : ℚ) (⟨275653,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_13v (by simp) n1050_6_13t7
private theorem n1050_6_13j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨440963,1048576,by decide,by decide⟩ : ℚ) (⟨275653,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_6_13v (by simp) n1050_6_13t8
private theorem n1050_5_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨275653,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_6_12j7 n1050_6_13j7
private theorem n1050_5_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨275653,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_6_12j8 n1050_6_13j8
private theorem n1050_5_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨275653,655360,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_7v (by simp) n1050_5_7t7
private theorem n1050_5_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨275653,655360,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_7v (by simp) n1050_5_7t8
private theorem n1050_5_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨275653,655360,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_7v (by simp) n1050_5_7t10
private theorem n1050_4_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_5_6j7 n1050_5_7j7
private theorem n1050_4_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_5_6j8 n1050_5_7j8
private theorem n1050_4_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172221,409600,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_5_6j10 n1050_5_7j10
private theorem n1050_3_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_4_2j7 n1050_4_3j7
private theorem n1050_3_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_4_2j8 n1050_4_3j8
private theorem n1050_3_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4303,10240,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_4_2j10 n1050_4_3j10
private theorem n1050_2_0j6 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1050_3_0j6 n1050_3_1j6
private theorem n1050_2_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_3_0j7 n1050_3_1j7
private theorem n1050_2_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_3_0j8 n1050_3_1j8
private theorem n1050_2_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨2693,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_3_0j10 n1050_3_1j10
private theorem n1050_2_1j6 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes84) n1050_2_1v (fun _ => activeSpan84) n1050_2_1t6
private theorem n1050_4_4j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨172507,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_4v (by simp) n1050_4_4t10
private theorem n1050_5_8j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨275883,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_8v (by simp) n1050_5_8t7
private theorem n1050_5_8j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨275883,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_8v (by simp) n1050_5_8t8
private theorem n1050_5_9j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨275883,655360,by decide,by decide⟩ : ℚ) (⟨172507,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_9v (by simp) n1050_5_9t7
private theorem n1050_5_9j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨275883,655360,by decide,by decide⟩ : ℚ) (⟨172507,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_9v (by simp) n1050_5_9t8
private theorem n1050_4_4j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨172507,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_5_8j7 n1050_5_9j7
private theorem n1050_4_4j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨172507,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_5_8j8 n1050_5_9j8
private theorem n1050_4_5j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172507,409600,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_5v (by simp) n1050_4_5t10
private theorem n1050_5_10j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172507,409600,by decide,by decide⟩ : ℚ) (⟨1380733,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_10v (by simp) n1050_5_10t7
private theorem n1050_5_10j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172507,409600,by decide,by decide⟩ : ℚ) (⟨1380733,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_10v (by simp) n1050_5_10t8
private theorem n1050_5_11j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1380733,3276800,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_11v (by simp) n1050_5_11t7
private theorem n1050_5_11j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨1380733,3276800,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_5_11v (by simp) n1050_5_11t8
private theorem n1050_4_5j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172507,409600,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_5_10j7 n1050_5_11j7
private theorem n1050_4_5j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨172507,409600,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_5_10j8 n1050_5_11j8
private theorem n1050_3_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_4_4j7 n1050_4_5j7
private theorem n1050_3_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_4_4j8 n1050_4_5j8
private theorem n1050_3_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨4317,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_4_4j10 n1050_4_5j10
private theorem n1050_4_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4317,10240,by decide,by decide⟩ : ℚ) (⟨34573,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_6v (by simp) n1050_4_6t7
private theorem n1050_4_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4317,10240,by decide,by decide⟩ : ℚ) (⟨34573,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_6v (by simp) n1050_4_6t8
private theorem n1050_4_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4317,10240,by decide,by decide⟩ : ℚ) (⟨34573,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_6v (by simp) n1050_4_6t10
private theorem n1050_4_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34573,81920,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_7v (by simp) n1050_4_7t7
private theorem n1050_4_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34573,81920,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_7v (by simp) n1050_4_7t8
private theorem n1050_4_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34573,81920,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_7v (by simp) n1050_4_7t10
private theorem n1050_3_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4317,10240,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_4_6j7 n1050_4_7j7
private theorem n1050_3_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4317,10240,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_4_6j8 n1050_4_7j8
private theorem n1050_3_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨4317,10240,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_4_6j10 n1050_4_7j10
private theorem n1050_2_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_3_2j7 n1050_3_3j7
private theorem n1050_2_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_3_2j8 n1050_3_3j8
private theorem n1050_2_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨2693,6400,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_3_2j10 n1050_3_3j10
private theorem n1050_1_0j6 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1050_2_0j6 n1050_2_1j6
private theorem n1050_1_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_2_0j7 n1050_2_1j7
private theorem n1050_1_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_2_0j8 n1050_2_1j8
private theorem n1050_1_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨169,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_2_0j10 n1050_2_1j10
private theorem n1050_1_1j6 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes84) n1050_1_1v (fun _ => activeSpan84) n1050_1_1t6
private theorem n1050_3_4j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨21679,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_3_4v (by simp) n1050_3_4t10
private theorem n1050_4_8j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨173247,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_8v (by simp) n1050_4_8t7
private theorem n1050_4_8j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨173247,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_8v (by simp) n1050_4_8t8
private theorem n1050_4_9j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨173247,409600,by decide,by decide⟩ : ℚ) (⟨21679,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_9v (by simp) n1050_4_9t7
private theorem n1050_4_9j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨173247,409600,by decide,by decide⟩ : ℚ) (⟨21679,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_9v (by simp) n1050_4_9t8
private theorem n1050_3_4j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨21679,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_4_8j7 n1050_4_9j7
private theorem n1050_3_4j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨21679,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_4_8j8 n1050_4_9j8
private theorem n1050_3_5j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21679,51200,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_3_5v (by simp) n1050_3_5t10
private theorem n1050_4_10j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21679,51200,by decide,by decide⟩ : ℚ) (⟨34721,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_10v (by simp) n1050_4_10t7
private theorem n1050_4_10j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21679,51200,by decide,by decide⟩ : ℚ) (⟨34721,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_10v (by simp) n1050_4_10t8
private theorem n1050_4_11j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34721,81920,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_11v (by simp) n1050_4_11t7
private theorem n1050_4_11j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨34721,81920,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_11v (by simp) n1050_4_11t8
private theorem n1050_3_5j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21679,51200,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_4_10j7 n1050_4_11j7
private theorem n1050_3_5j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21679,51200,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_4_10j8 n1050_4_11j8
private theorem n1050_2_2j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_3_4j7 n1050_3_5j7
private theorem n1050_2_2j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_3_4j8 n1050_3_5j8
private theorem n1050_2_2j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨543,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_3_4j10 n1050_3_5j10
private theorem n1050_3_6j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨21749,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_3_6v (by simp) n1050_3_6t10
private theorem n1050_4_12j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨173891,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_12v (by simp) n1050_4_12t7
private theorem n1050_4_12j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨173891,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_12v (by simp) n1050_4_12t8
private theorem n1050_4_13j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨173891,409600,by decide,by decide⟩ : ℚ) (⟨21749,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_13v (by simp) n1050_4_13t7
private theorem n1050_4_13j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨173891,409600,by decide,by decide⟩ : ℚ) (⟨21749,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_4_13v (by simp) n1050_4_13t8
private theorem n1050_3_6j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨21749,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_4_12j7 n1050_4_13j7
private theorem n1050_3_6j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨21749,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_4_12j8 n1050_4_13j8
private theorem n1050_3_7j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21749,51200,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_3_7v (by simp) n1050_3_7t7
private theorem n1050_3_7j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21749,51200,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_3_7v (by simp) n1050_3_7t8
private theorem n1050_3_7j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21749,51200,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1050_3_7v (by simp) n1050_3_7t10
private theorem n1050_2_3j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_3_6j7 n1050_3_7j7
private theorem n1050_2_3j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_3_6j8 n1050_3_7j8
private theorem n1050_2_3j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨543,1280,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_3_6j10 n1050_3_7j10
private theorem n1050_1_1j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_2_2j7 n1050_2_3j7
private theorem n1050_1_1j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_2_2j8 n1050_2_3j8
private theorem n1050_1_1j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨169,400,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_2_2j10 n1050_2_3j10
private theorem n1050_0_0j6 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1050_1_0j6 n1050_1_1j6
private theorem n1050_0_0j7 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1050_1_0j7 n1050_1_1j7
private theorem n1050_0_0j8 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1050_1_0j8 n1050_1_1j8
private theorem n1050_0_0j10 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1050_1_0j10 n1050_1_1j10
private theorem n1050_0_0j4 : SpanFeatureComponent (atomOwner ⟨1050,by decide⟩) 84 (⟨21,50,by decide,by decide⟩ : ℚ) (⟨17,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion91.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1050_valid endpointValue1051_valid endpointPass1050_4
theorem atomReplay1050 : Numerics.SpanFeatureBounds (atomOwner ⟨1050,by decide⟩) (atomSpan ⟨1050,by decide⟩) (atomLeft ⟨1050,by decide⟩) (atomRight ⟨1050,by decide⟩) := by
  have hs : atomSpan ⟨1050,by decide⟩ = 84 := by decide +kernel
  have hl : atomLeft ⟨1050,by decide⟩ = (⟨21,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1050,by decide⟩ = (⟨17,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1050_0_0j0
  · exact n1050_0_0j1
  · exact n1050_0_0j2
  · exact n1050_0_0j3
  · exact n1050_0_0j4
  · exact n1050_0_0j5
  · exact n1050_0_0j6
  · exact n1050_0_0j7
  · exact n1050_0_0j8
  · exact n1050_0_0j9
  · exact n1050_0_0j10
private theorem n1051_0_0j0 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_0_0v (by simp) n1051_0_0t0
private theorem n1051_0_0j1 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_0_0v (by simp) n1051_0_0t1
private theorem n1051_0_0j2 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_0_0v (by simp) n1051_0_0t2
private theorem n1051_0_0j3 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_0_0v (by simp) n1051_0_0t3
private theorem n1051_0_0j6 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes85) n1051_0_0v (fun _ => activeSpan85) n1051_0_0t6
private theorem n1051_0_0j9 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_0_0v (by simp) n1051_0_0t9
private theorem n1051_1_0j5 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨2297,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_1_0v (by simp) n1051_1_0t5
private theorem n1051_1_0j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨2297,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_1_0v (by simp) n1051_1_0t10
private theorem n1051_2_0j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨73457,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_2_0v (by simp) n1051_2_0t7
private theorem n1051_2_0j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨73457,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_2_0v (by simp) n1051_2_0t8
private theorem n1051_2_1j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨73457,172800,by decide,by decide⟩ : ℚ) (⟨2297,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_2_1v (by simp) n1051_2_1t7
private theorem n1051_2_1j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨73457,172800,by decide,by decide⟩ : ℚ) (⟨2297,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_2_1v (by simp) n1051_2_1t8
private theorem n1051_1_0j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨2297,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_2_0j7 n1051_2_1j7
private theorem n1051_1_0j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨2297,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_2_0j8 n1051_2_1j8
private theorem n1051_1_1j5 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_1_1v (by simp) n1051_1_1t5
private theorem n1051_3_4j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨117659,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_3_4v (by simp) n1051_3_4t7
private theorem n1051_3_4j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨117659,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_3_4v (by simp) n1051_3_4t8
private theorem n1051_3_4j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨117659,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_3_4v (by simp) n1051_3_4t10
private theorem n1051_3_5j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨117659,276480,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_3_5v (by simp) n1051_3_5t10
private theorem n1051_4_10j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨117659,276480,by decide,by decide⟩ : ℚ) (⟨4707541,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_10v (by simp) n1051_4_10t7
private theorem n1051_4_10j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨117659,276480,by decide,by decide⟩ : ℚ) (⟨4707541,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_10v (by simp) n1051_4_10t8
private theorem n1051_4_11j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨4707541,11059200,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_11v (by simp) n1051_4_11t7
private theorem n1051_4_11j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨4707541,11059200,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_11v (by simp) n1051_4_11t8
private theorem n1051_3_5j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨117659,276480,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_4_10j7 n1051_4_11j7
private theorem n1051_3_5j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨117659,276480,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_4_10j8 n1051_4_11j8
private theorem n1051_2_2j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_3_4j7 n1051_3_5j7
private theorem n1051_2_2j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_3_4j8 n1051_3_5j8
private theorem n1051_2_2j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨109,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_3_4j10 n1051_3_5j10
private theorem n1051_4_12j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨4710131,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_12v (by simp) n1051_4_12t7
private theorem n1051_4_12j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨4710131,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_12v (by simp) n1051_4_12t8
private theorem n1051_4_12j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨4710131,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_12v (by simp) n1051_4_12t10
private theorem n1051_4_13j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨4710131,11059200,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_4_13v (by simp) n1051_4_13t10
private theorem n1051_5_26j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨4710131,11059200,by decide,by decide⟩ : ℚ) (⟨1395799,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_26v (by simp) n1051_5_26t7
private theorem n1051_5_26j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨4710131,11059200,by decide,by decide⟩ : ℚ) (⟨1395799,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_26v (by simp) n1051_5_26t8
private theorem n1051_5_27j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨1395799,3276800,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_27v (by simp) n1051_5_27t7
private theorem n1051_5_27j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨1395799,3276800,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_27v (by simp) n1051_5_27t8
private theorem n1051_4_13j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨4710131,11059200,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_5_26j7 n1051_5_27j7
private theorem n1051_4_13j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨4710131,11059200,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_5_26j8 n1051_5_27j8
private theorem n1051_3_6j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_4_12j7 n1051_4_13j7
private theorem n1051_3_6j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_4_12j8 n1051_4_13j8
private theorem n1051_3_6j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨588941,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_4_12j10 n1051_4_13j10
private theorem n1051_5_28j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨7539599,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_28v (by simp) n1051_5_28t7
private theorem n1051_5_28j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨7539599,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_28v (by simp) n1051_5_28t8
private theorem n1051_5_28j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨7539599,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_28v (by simp) n1051_5_28t10
private theorem n1051_5_29j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨7539599,17694720,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_5_29v (by simp) n1051_5_29t10
private theorem n1051_6_58j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨7539599,17694720,by decide,by decide⟩ : ℚ) (⟨301607389,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_58v (by simp) n1051_6_58t7
private theorem n1051_6_58j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨7539599,17694720,by decide,by decide⟩ : ℚ) (⟨301607389,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_58v (by simp) n1051_6_58t8
private theorem n1051_6_59j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨301607389,707788800,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_59v (by simp) n1051_6_59t7
private theorem n1051_6_59j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨301607389,707788800,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_59v (by simp) n1051_6_59t8
private theorem n1051_5_29j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨7539599,17694720,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_6_58j7 n1051_6_59j7
private theorem n1051_5_29j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨7539599,17694720,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_6_58j8 n1051_6_59j8
private theorem n1051_4_14j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_5_28j7 n1051_5_29j7
private theorem n1051_4_14j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_5_28j8 n1051_5_29j8
private theorem n1051_4_14j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨34911,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_5_28j10 n1051_5_29j10
private theorem n1051_6_60j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨301654907,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_60v (by simp) n1051_6_60t7
private theorem n1051_6_60j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨301654907,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_60v (by simp) n1051_6_60t8
private theorem n1051_6_60j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨301654907,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_60v (by simp) n1051_6_60t10
private theorem n1051_6_61j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨301654907,707788800,by decide,by decide⟩ : ℚ) (⟨37709873,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_61v (by simp) n1051_6_61t7
private theorem n1051_6_61j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨301654907,707788800,by decide,by decide⟩ : ℚ) (⟨37709873,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_61v (by simp) n1051_6_61t8
private theorem n1051_6_61j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨301654907,707788800,by decide,by decide⟩ : ℚ) (⟨37709873,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_6_61v (by simp) n1051_6_61t10
private theorem n1051_5_30j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨37709873,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_6_60j7 n1051_6_61j7
private theorem n1051_5_30j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨37709873,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_6_60j8 n1051_6_61j8
private theorem n1051_5_30j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨37709873,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_6_60j10 n1051_6_61j10
private theorem n1051_7_124j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨482705759,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_7_124v (by simp) n1051_7_124t7
private theorem n1051_7_124j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨482705759,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_7_124v (by simp) n1051_7_124t8
private theorem n1051_7_124j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨482705759,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_7_124v (by simp) n1051_7_124t10
private theorem n1051_7_125j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨482705759,1132462080,by decide,by decide⟩ : ℚ) (⟨2234839,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_7_125v (by simp) n1051_7_125t7
private theorem n1051_7_125j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨482705759,1132462080,by decide,by decide⟩ : ℚ) (⟨2234839,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_7_125v (by simp) n1051_7_125t8
private theorem n1051_7_125j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨482705759,1132462080,by decide,by decide⟩ : ℚ) (⟨2234839,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_7_125v (by simp) n1051_7_125t10
private theorem n1051_6_62j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨2234839,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_7_124j7 n1051_7_125j7
private theorem n1051_6_62j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨2234839,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_7_124j8 n1051_7_125j8
private theorem n1051_6_62j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨2234839,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_7_124j10 n1051_7_125j10
private theorem n1051_7_126j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_7_126v (by simp) n1051_7_126t10
private theorem n1051_8_252j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨19309399451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_252v (by simp) n1051_8_252t7
private theorem n1051_8_252j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨19309399451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_252v (by simp) n1051_8_252t8
private theorem n1051_8_253j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨19309399451,45298483200,by decide,by decide⟩ : ℚ) (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_253v (by simp) n1051_8_253t7
private theorem n1051_8_253j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨19309399451,45298483200,by decide,by decide⟩ : ℚ) (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_253v (by simp) n1051_8_253t8
private theorem n1051_7_126j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_8_252j7 n1051_8_253j7
private theorem n1051_7_126j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_8_252j8 n1051_8_253j8
private theorem n1051_8_254j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) (⟨143038391,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_254v (by simp) n1051_8_254t7
private theorem n1051_8_254j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) (⟨143038391,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_254v (by simp) n1051_8_254t8
private theorem n1051_8_254j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) (⟨143038391,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_254v (by simp) n1051_8_254t10
private theorem n1051_8_255j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨143038391,335544320,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_255v (by simp) n1051_8_255t7
private theorem n1051_8_255j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨143038391,335544320,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_255v (by simp) n1051_8_255t8
private theorem n1051_8_255j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨143038391,335544320,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1051_8_255v (by simp) n1051_8_255t10
private theorem n1051_7_127j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_8_254j7 n1051_8_255j7
private theorem n1051_7_127j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_8_254j8 n1051_8_255j8
private theorem n1051_7_127j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2413723841,5662310400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_8_254j10 n1051_8_255j10
private theorem n1051_6_63j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_7_126j7 n1051_7_127j7
private theorem n1051_6_63j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_7_126j8 n1051_7_127j8
private theorem n1051_6_63j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2234839,5242880,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_7_126j10 n1051_7_127j10
private theorem n1051_5_31j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_6_62j7 n1051_6_63j7
private theorem n1051_5_31j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_6_62j8 n1051_6_63j8
private theorem n1051_5_31j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨37709873,88473600,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_6_62j10 n1051_6_63j10
private theorem n1051_4_15j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_5_30j7 n1051_5_31j7
private theorem n1051_4_15j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_5_30j8 n1051_5_31j8
private theorem n1051_4_15j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨34911,81920,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_5_30j10 n1051_5_31j10
private theorem n1051_3_7j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_4_14j7 n1051_4_15j7
private theorem n1051_3_7j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_4_14j8 n1051_4_15j8
private theorem n1051_3_7j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨588941,1382400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_4_14j10 n1051_4_15j10
private theorem n1051_2_3j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_3_6j7 n1051_3_7j7
private theorem n1051_2_3j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_3_6j8 n1051_3_7j8
private theorem n1051_2_3j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨109,256,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_3_6j10 n1051_3_7j10
private theorem n1051_1_1j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_2_2j7 n1051_2_3j7
private theorem n1051_1_1j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_2_2j8 n1051_2_3j8
private theorem n1051_1_1j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨2297,5400,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_2_2j10 n1051_2_3j10
private theorem n1051_0_0j5 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1051_1_0j5 n1051_1_1j5
private theorem n1051_0_0j7 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1051_1_0j7 n1051_1_1j7
private theorem n1051_0_0j8 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1051_1_0j8 n1051_1_1j8
private theorem n1051_0_0j10 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1051_1_0j10 n1051_1_1j10
private theorem n1051_0_0j4 : SpanFeatureComponent (atomOwner ⟨1051,by decide⟩) 85 (⟨17,40,by decide,by decide⟩ : ℚ) (⟨1151,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion92.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1051_valid endpointValue1052_valid endpointPass1051_4
theorem atomReplay1051 : Numerics.SpanFeatureBounds (atomOwner ⟨1051,by decide⟩) (atomSpan ⟨1051,by decide⟩) (atomLeft ⟨1051,by decide⟩) (atomRight ⟨1051,by decide⟩) := by
  have hs : atomSpan ⟨1051,by decide⟩ = 85 := by decide +kernel
  have hl : atomLeft ⟨1051,by decide⟩ = (⟨17,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1051,by decide⟩ = (⟨1151,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1051_0_0j0
  · exact n1051_0_0j1
  · exact n1051_0_0j2
  · exact n1051_0_0j3
  · exact n1051_0_0j4
  · exact n1051_0_0j5
  · exact n1051_0_0j6
  · exact n1051_0_0j7
  · exact n1051_0_0j8
  · exact n1051_0_0j9
  · exact n1051_0_0j10
private theorem n1052_0_0j0 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_0_0v (by simp) n1052_0_0t0
private theorem n1052_0_0j1 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_0_0v (by simp) n1052_0_0t1
private theorem n1052_0_0j2 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_0_0v (by simp) n1052_0_0t2
private theorem n1052_0_0j3 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_0_0v (by simp) n1052_0_0t3
private theorem n1052_0_0j9 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_0_0v (by simp) n1052_0_0t9
private theorem n1052_1_0j5 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_1_0v (by simp) n1052_1_0t5
private theorem n1052_2_0j6 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes85) n1052_2_0v (fun _ => activeSpan85) n1052_2_0t6
private theorem n1052_9_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨3862193843,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_0v (by simp) n1052_9_0t7
private theorem n1052_9_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨3862193843,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_0v (by simp) n1052_9_0t8
private theorem n1052_9_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨3862193843,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_0v (by simp) n1052_9_0t10
private theorem n1052_9_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨3862193843,9059696640,by decide,by decide⟩ : ℚ) (⟨89404461,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_1v (by simp) n1052_9_1t7
private theorem n1052_9_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨3862193843,9059696640,by decide,by decide⟩ : ℚ) (⟨89404461,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_1v (by simp) n1052_9_1t8
private theorem n1052_9_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨3862193843,9059696640,by decide,by decide⟩ : ℚ) (⟨89404461,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_1v (by simp) n1052_9_1t10
private theorem n1052_8_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨89404461,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_9_0j7 n1052_9_1j7
private theorem n1052_8_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨89404461,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_9_0j8 n1052_9_1j8
private theorem n1052_8_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨89404461,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_9_0j10 n1052_9_1j10
private theorem n1052_8_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨89404461,209715200,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_1v (by simp) n1052_8_1t10
private theorem n1052_9_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨89404461,209715200,by decide,by decide⟩ : ℚ) (⟨19311758693,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_2v (by simp) n1052_9_2t7
private theorem n1052_9_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨89404461,209715200,by decide,by decide⟩ : ℚ) (⟨19311758693,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_2v (by simp) n1052_9_2t8
private theorem n1052_9_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨19311758693,45298483200,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_3v (by simp) n1052_9_3t7
private theorem n1052_9_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨19311758693,45298483200,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_3v (by simp) n1052_9_3t8
private theorem n1052_8_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨89404461,209715200,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_9_2j7 n1052_9_3j7
private theorem n1052_8_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨89404461,209715200,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_9_2j8 n1052_9_3j8
private theorem n1052_7_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_0j7 n1052_8_1j7
private theorem n1052_7_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_8_0j8 n1052_8_1j8
private theorem n1052_7_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨60350483,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_8_0j10 n1052_8_1j10
private theorem n1052_8_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60350483,141557760,by decide,by decide⟩ : ℚ) (⟨482823713,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_2v (by simp) n1052_8_2t7
private theorem n1052_8_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60350483,141557760,by decide,by decide⟩ : ℚ) (⟨482823713,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_2v (by simp) n1052_8_2t8
private theorem n1052_8_2j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60350483,141557760,by decide,by decide⟩ : ℚ) (⟨482823713,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_2v (by simp) n1052_8_2t10
private theorem n1052_8_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨482823713,1132462080,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_3v (by simp) n1052_8_3t7
private theorem n1052_8_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨482823713,1132462080,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_3v (by simp) n1052_8_3t8
private theorem n1052_8_3j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨482823713,1132462080,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_3v (by simp) n1052_8_3t10
private theorem n1052_7_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60350483,141557760,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_2j7 n1052_8_3j7
private theorem n1052_7_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60350483,141557760,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_8_2j8 n1052_8_3j8
private theorem n1052_7_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60350483,141557760,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_8_2j10 n1052_8_3j10
private theorem n1052_6_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_0j7 n1052_7_1j7
private theorem n1052_6_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_0j8 n1052_7_1j8
private theorem n1052_6_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨1397117,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_7_0j10 n1052_7_1j10
private theorem n1052_7_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1397117,3276800,by decide,by decide⟩ : ℚ) (⟨301802309,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_2v (by simp) n1052_7_2t7
private theorem n1052_7_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1397117,3276800,by decide,by decide⟩ : ℚ) (⟨301802309,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_2v (by simp) n1052_7_2t8
private theorem n1052_7_2j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1397117,3276800,by decide,by decide⟩ : ℚ) (⟨301802309,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_2v (by simp) n1052_7_2t10
private theorem n1052_7_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨301802309,707788800,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_3v (by simp) n1052_7_3t7
private theorem n1052_7_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨301802309,707788800,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_3v (by simp) n1052_7_3t8
private theorem n1052_7_3j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨301802309,707788800,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_3v (by simp) n1052_7_3t10
private theorem n1052_6_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1397117,3276800,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_2j7 n1052_7_3j7
private theorem n1052_6_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1397117,3276800,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_2j8 n1052_7_3j8
private theorem n1052_6_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1397117,3276800,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_7_2j10 n1052_7_3j10
private theorem n1052_5_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_0j7 n1052_6_1j7
private theorem n1052_5_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_0j8 n1052_6_1j8
private theorem n1052_5_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨943211,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_6_0j10 n1052_6_1j10
private theorem n1052_6_2j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨7546961,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_2v (by simp) n1052_6_2t10
private theorem n1052_7_4j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨11179737,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_4v (by simp) n1052_7_4t7
private theorem n1052_7_4j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨11179737,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_4v (by simp) n1052_7_4t8
private theorem n1052_7_5j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11179737,26214400,by decide,by decide⟩ : ℚ) (⟨7546961,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_5v (by simp) n1052_7_5t7
private theorem n1052_7_5j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11179737,26214400,by decide,by decide⟩ : ℚ) (⟨7546961,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_5v (by simp) n1052_7_5t8
private theorem n1052_6_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨7546961,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_4j7 n1052_7_5j7
private theorem n1052_6_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨7546961,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_4j8 n1052_7_5j8
private theorem n1052_6_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7546961,17694720,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_3v (by simp) n1052_6_3t7
private theorem n1052_6_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7546961,17694720,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_3v (by simp) n1052_6_3t8
private theorem n1052_6_3j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7546961,17694720,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_3v (by simp) n1052_6_3t10
private theorem n1052_5_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_2j7 n1052_6_3j7
private theorem n1052_5_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_2j8 n1052_6_3j8
private theorem n1052_5_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨943211,2211840,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_6_2j10 n1052_6_3j10
private theorem n1052_4_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_0j7 n1052_5_1j7
private theorem n1052_4_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_0j8 n1052_5_1j8
private theorem n1052_4_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨21841,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_5_0j10 n1052_5_1j10
private theorem n1052_5_2j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨4719293,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_2v (by simp) n1052_5_2t10
private theorem n1052_6_4j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨37747763,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_4v (by simp) n1052_6_4t7
private theorem n1052_6_4j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨37747763,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_4v (by simp) n1052_6_4t8
private theorem n1052_6_5j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨37747763,88473600,by decide,by decide⟩ : ℚ) (⟨4719293,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_5v (by simp) n1052_6_5t7
private theorem n1052_6_5j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨37747763,88473600,by decide,by decide⟩ : ℚ) (⟨4719293,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_5v (by simp) n1052_6_5t8
private theorem n1052_5_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨4719293,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_4j7 n1052_6_5j7
private theorem n1052_5_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨4719293,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_4j8 n1052_6_5j8
private theorem n1052_5_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4719293,11059200,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_3v (by simp) n1052_5_3t7
private theorem n1052_5_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4719293,11059200,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_3v (by simp) n1052_5_3t8
private theorem n1052_5_3j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4719293,11059200,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_3v (by simp) n1052_5_3t10
private theorem n1052_4_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_2j7 n1052_5_3j7
private theorem n1052_4_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_2j8 n1052_5_3j8
private theorem n1052_4_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨21841,51200,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_5_2j10 n1052_5_3j10
private theorem n1052_3_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_0j7 n1052_4_1j7
private theorem n1052_3_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_0j8 n1052_4_1j8
private theorem n1052_3_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨14753,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_4_0j10 n1052_4_1j10
private theorem n1052_4_2j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨118109,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_2v (by simp) n1052_4_2t10
private theorem n1052_5_4j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨174913,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_4v (by simp) n1052_5_4t7
private theorem n1052_5_4j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨174913,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_4v (by simp) n1052_5_4t8
private theorem n1052_5_5j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨174913,409600,by decide,by decide⟩ : ℚ) (⟨118109,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_5v (by simp) n1052_5_5t7
private theorem n1052_5_5j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨174913,409600,by decide,by decide⟩ : ℚ) (⟨118109,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_5v (by simp) n1052_5_5t8
private theorem n1052_4_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨118109,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_4j7 n1052_5_5j7
private theorem n1052_4_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨118109,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_4j8 n1052_5_5j8
private theorem n1052_4_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨118109,276480,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_3v (by simp) n1052_4_3t7
private theorem n1052_4_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨118109,276480,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_3v (by simp) n1052_4_3t8
private theorem n1052_4_3j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨118109,276480,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_3v (by simp) n1052_4_3t10
private theorem n1052_3_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_2j7 n1052_4_3j7
private theorem n1052_3_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_2j8 n1052_4_3j8
private theorem n1052_3_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨14753,34560,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_4_2j10 n1052_4_3j10
private theorem n1052_2_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_3_0j7 n1052_3_1j7
private theorem n1052_2_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_3_0j8 n1052_3_1j8
private theorem n1052_2_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨171,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_3_0j10 n1052_3_1j10
private theorem n1052_2_1j6 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes85) n1052_2_1v (fun _ => activeSpan85) n1052_2_1t6
private theorem n1052_3_2j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨73979,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_3_2v (by simp) n1052_3_2t10
private theorem n1052_4_4j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨591407,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_4v (by simp) n1052_4_4t7
private theorem n1052_4_4j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨591407,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_4v (by simp) n1052_4_4t8
private theorem n1052_4_5j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨591407,1382400,by decide,by decide⟩ : ℚ) (⟨73979,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_5v (by simp) n1052_4_5t7
private theorem n1052_4_5j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨591407,1382400,by decide,by decide⟩ : ℚ) (⟨73979,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_5v (by simp) n1052_4_5t8
private theorem n1052_3_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨73979,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_4j7 n1052_4_5j7
private theorem n1052_3_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨73979,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_4j8 n1052_4_5j8
private theorem n1052_3_3j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨73979,172800,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_3_3v (by simp) n1052_3_3t10
private theorem n1052_4_6j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨73979,172800,by decide,by decide⟩ : ℚ) (⟨4387,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_6v (by simp) n1052_4_6t7
private theorem n1052_4_6j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨73979,172800,by decide,by decide⟩ : ℚ) (⟨4387,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_6v (by simp) n1052_4_6t8
private theorem n1052_4_7j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4387,10240,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_7v (by simp) n1052_4_7t7
private theorem n1052_4_7j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4387,10240,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_7v (by simp) n1052_4_7t8
private theorem n1052_3_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨73979,172800,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_6j7 n1052_4_7j7
private theorem n1052_3_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨73979,172800,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_6j8 n1052_4_7j8
private theorem n1052_2_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_3_2j7 n1052_3_3j7
private theorem n1052_2_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_3_2j8 n1052_3_3j8
private theorem n1052_2_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨171,400,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_3_2j10 n1052_3_3j10
private theorem n1052_1_0j6 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1052_2_0j6 n1052_2_1j6
private theorem n1052_1_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_2_0j7 n1052_2_1j7
private theorem n1052_1_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_2_0j8 n1052_2_1j8
private theorem n1052_1_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨463,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_2_0j10 n1052_2_1j10
private theorem n1052_2_2j5 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_2_2v (by simp) n1052_2_2t5
private theorem n1052_2_2j6 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes85) n1052_2_2v (fun _ => activeSpan85) n1052_2_2t6
private theorem n1052_4_8j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨593011,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_8v (by simp) n1052_4_8t7
private theorem n1052_4_8j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨593011,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_8v (by simp) n1052_4_8t8
private theorem n1052_4_8j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨593011,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_8v (by simp) n1052_4_8t10
private theorem n1052_4_9j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593011,1382400,by decide,by decide⟩ : ℚ) (⟨2747,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_9v (by simp) n1052_4_9t7
private theorem n1052_4_9j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593011,1382400,by decide,by decide⟩ : ℚ) (⟨2747,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_9v (by simp) n1052_4_9t8
private theorem n1052_4_9j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593011,1382400,by decide,by decide⟩ : ℚ) (⟨2747,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_9v (by simp) n1052_4_9t10
private theorem n1052_3_4j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨2747,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_8j7 n1052_4_9j7
private theorem n1052_3_4j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨2747,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_8j8 n1052_4_9j8
private theorem n1052_3_4j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨2747,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_4_8j10 n1052_4_9j10
private theorem n1052_4_10j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2747,6400,by decide,by decide⟩ : ℚ) (⟨593657,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_10v (by simp) n1052_4_10t7
private theorem n1052_4_10j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2747,6400,by decide,by decide⟩ : ℚ) (⟨593657,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_10v (by simp) n1052_4_10t8
private theorem n1052_4_10j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2747,6400,by decide,by decide⟩ : ℚ) (⟨593657,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_10v (by simp) n1052_4_10t10
private theorem n1052_4_11j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593657,1382400,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_4_11v (by simp) n1052_4_11t10
private theorem n1052_5_22j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593657,1382400,by decide,by decide⟩ : ℚ) (⟨175939,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_22v (by simp) n1052_5_22t7
private theorem n1052_5_22j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593657,1382400,by decide,by decide⟩ : ℚ) (⟨175939,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_22v (by simp) n1052_5_22t8
private theorem n1052_5_23j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨175939,409600,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_23v (by simp) n1052_5_23t7
private theorem n1052_5_23j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨175939,409600,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_23v (by simp) n1052_5_23t8
private theorem n1052_4_11j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593657,1382400,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_22j7 n1052_5_23j7
private theorem n1052_4_11j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨593657,1382400,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_22j8 n1052_5_23j8
private theorem n1052_3_5j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2747,6400,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_10j7 n1052_4_11j7
private theorem n1052_3_5j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2747,6400,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_10j8 n1052_4_11j8
private theorem n1052_3_5j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2747,6400,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_4_10j10 n1052_4_11j10
private theorem n1052_2_2j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_3_4j7 n1052_3_5j7
private theorem n1052_2_2j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_3_4j8 n1052_3_5j8
private theorem n1052_2_2j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨58,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_3_4j10 n1052_3_5j10
private theorem n1052_2_3j5 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_2_3v (by simp) n1052_2_3t5
private theorem n1052_2_3j6 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes85) n1052_2_3v (fun _ => activeSpan85) n1052_2_3t6
private theorem n1052_5_24j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨4752271,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_24v (by simp) n1052_5_24t7
private theorem n1052_5_24j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨4752271,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_24v (by simp) n1052_5_24t8
private theorem n1052_5_24j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨4752271,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_24v (by simp) n1052_5_24t10
private theorem n1052_5_25j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4752271,11059200,by decide,by decide⟩ : ℚ) (⟨4401,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_25v (by simp) n1052_5_25t7
private theorem n1052_5_25j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4752271,11059200,by decide,by decide⟩ : ℚ) (⟨4401,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_25v (by simp) n1052_5_25t8
private theorem n1052_5_25j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4752271,11059200,by decide,by decide⟩ : ℚ) (⟨4401,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_25v (by simp) n1052_5_25t10
private theorem n1052_4_12j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨4401,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_24j7 n1052_5_25j7
private theorem n1052_4_12j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨4401,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_24j8 n1052_5_25j8
private theorem n1052_4_12j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨4401,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_5_24j10 n1052_5_25j10
private theorem n1052_5_26j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4401,10240,by decide,by decide⟩ : ℚ) (⟨4753781,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_26v (by simp) n1052_5_26t7
private theorem n1052_5_26j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4401,10240,by decide,by decide⟩ : ℚ) (⟨4753781,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_26v (by simp) n1052_5_26t8
private theorem n1052_5_26j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4401,10240,by decide,by decide⟩ : ℚ) (⟨4753781,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_26v (by simp) n1052_5_26t10
private theorem n1052_5_27j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4753781,11059200,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_5_27v (by simp) n1052_5_27t10
private theorem n1052_6_54j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4753781,11059200,by decide,by decide⟩ : ℚ) (⟨1408619,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_54v (by simp) n1052_6_54t7
private theorem n1052_6_54j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4753781,11059200,by decide,by decide⟩ : ℚ) (⟨1408619,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_54v (by simp) n1052_6_54t8
private theorem n1052_6_55j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408619,3276800,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_55v (by simp) n1052_6_55t7
private theorem n1052_6_55j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408619,3276800,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_55v (by simp) n1052_6_55t8
private theorem n1052_5_27j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4753781,11059200,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_54j7 n1052_6_55j7
private theorem n1052_5_27j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4753781,11059200,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_54j8 n1052_6_55j8
private theorem n1052_4_13j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4401,10240,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_26j7 n1052_5_27j7
private theorem n1052_4_13j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4401,10240,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_26j8 n1052_5_27j8
private theorem n1052_4_13j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨4401,10240,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_5_26j10 n1052_5_27j10
private theorem n1052_3_6j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_12j7 n1052_4_13j7
private theorem n1052_3_6j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_12j8 n1052_4_13j8
private theorem n1052_3_6j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨74287,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_4_12j10 n1052_4_13j10
private theorem n1052_6_56j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨7607387,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_56v (by simp) n1052_6_56t7
private theorem n1052_6_56j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨7607387,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_56v (by simp) n1052_6_56t8
private theorem n1052_6_56j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨7607387,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_56v (by simp) n1052_6_56t10
private theorem n1052_6_57j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7607387,17694720,by decide,by decide⟩ : ℚ) (⟨35221,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_57v (by simp) n1052_6_57t7
private theorem n1052_6_57j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7607387,17694720,by decide,by decide⟩ : ℚ) (⟨35221,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_57v (by simp) n1052_6_57t8
private theorem n1052_6_57j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7607387,17694720,by decide,by decide⟩ : ℚ) (⟨35221,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_57v (by simp) n1052_6_57t10
private theorem n1052_5_28j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨35221,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_56j7 n1052_6_57j7
private theorem n1052_5_28j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨35221,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_56j8 n1052_6_57j8
private theorem n1052_5_28j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨35221,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_6_56j10 n1052_6_57j10
private theorem n1052_6_58j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨35221,81920,by decide,by decide⟩ : ℚ) (⟨38040173,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_58v (by simp) n1052_6_58t8
private theorem n1052_6_58j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨35221,81920,by decide,by decide⟩ : ℚ) (⟨38040173,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_58v (by simp) n1052_6_58t10
private theorem n1052_7_116j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨35221,81920,by decide,by decide⟩ : ℚ) (⟨304315667,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_116v (by simp) n1052_7_116t7
private theorem n1052_7_117j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304315667,707788800,by decide,by decide⟩ : ℚ) (⟨38040173,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_117v (by simp) n1052_7_117t7
private theorem n1052_6_58j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨35221,81920,by decide,by decide⟩ : ℚ) (⟨38040173,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_116j7 n1052_7_117j7
private theorem n1052_6_59j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨38040173,88473600,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_6_59v (by simp) n1052_6_59t10
private theorem n1052_7_118j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨38040173,88473600,by decide,by decide⟩ : ℚ) (⟨2254271,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_118v (by simp) n1052_7_118t7
private theorem n1052_7_118j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨38040173,88473600,by decide,by decide⟩ : ℚ) (⟨2254271,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_118v (by simp) n1052_7_118t8
private theorem n1052_7_119j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2254271,5242880,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_119v (by simp) n1052_7_119t7
private theorem n1052_7_119j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2254271,5242880,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_119v (by simp) n1052_7_119t8
private theorem n1052_6_59j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨38040173,88473600,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_118j7 n1052_7_119j7
private theorem n1052_6_59j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨38040173,88473600,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_118j8 n1052_7_119j8
private theorem n1052_5_29j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨35221,81920,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_58j7 n1052_6_59j7
private theorem n1052_5_29j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨35221,81920,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_58j8 n1052_6_59j8
private theorem n1052_5_29j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨35221,81920,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_6_58j10 n1052_6_59j10
private theorem n1052_4_14j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_28j7 n1052_5_29j7
private theorem n1052_4_14j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_28j8 n1052_5_29j8
private theorem n1052_4_14j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨594397,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_5_28j10 n1052_5_29j10
private theorem n1052_7_120j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨60867083,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_120v (by simp) n1052_7_120t7
private theorem n1052_7_120j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨60867083,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_120v (by simp) n1052_7_120t8
private theorem n1052_7_120j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨60867083,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_120v (by simp) n1052_7_120t10
private theorem n1052_7_121j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60867083,141557760,by decide,by decide⟩ : ℚ) (⟨1408977,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_121v (by simp) n1052_7_121t7
private theorem n1052_7_121j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60867083,141557760,by decide,by decide⟩ : ℚ) (⟨1408977,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_121v (by simp) n1052_7_121t8
private theorem n1052_7_121j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨60867083,141557760,by decide,by decide⟩ : ℚ) (⟨1408977,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_121v (by simp) n1052_7_121t10
private theorem n1052_6_60j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨1408977,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_120j7 n1052_7_121j7
private theorem n1052_6_60j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨1408977,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_120j8 n1052_7_121j8
private theorem n1052_6_60j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨1408977,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_7_120j10 n1052_7_121j10
private theorem n1052_7_122j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408977,3276800,by decide,by decide⟩ : ℚ) (⟨304342109,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_122v (by simp) n1052_7_122t8
private theorem n1052_7_122j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408977,3276800,by decide,by decide⟩ : ℚ) (⟨304342109,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_122v (by simp) n1052_7_122t10
private theorem n1052_8_244j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408977,3276800,by decide,by decide⟩ : ℚ) (⟨2434725107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_244v (by simp) n1052_8_244t7
private theorem n1052_8_245j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434725107,5662310400,by decide,by decide⟩ : ℚ) (⟨304342109,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_245v (by simp) n1052_8_245t7
private theorem n1052_7_122j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408977,3276800,by decide,by decide⟩ : ℚ) (⟨304342109,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_244j7 n1052_8_245j7
private theorem n1052_7_123j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304342109,707788800,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_123v (by simp) n1052_7_123t8
private theorem n1052_7_123j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304342109,707788800,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_123v (by simp) n1052_7_123t10
private theorem n1052_8_246j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304342109,707788800,by decide,by decide⟩ : ℚ) (⟨18035167,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_246v (by simp) n1052_8_246t7
private theorem n1052_8_247j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨18035167,41943040,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_247v (by simp) n1052_8_247t7
private theorem n1052_7_123j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304342109,707788800,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_246j7 n1052_8_247j7
private theorem n1052_6_61j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408977,3276800,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_122j7 n1052_7_123j7
private theorem n1052_6_61j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408977,3276800,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_122j8 n1052_7_123j8
private theorem n1052_6_61j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1408977,3276800,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_7_122j10 n1052_7_123j10
private theorem n1052_5_30j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_60j7 n1052_6_61j7
private theorem n1052_5_30j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_60j8 n1052_6_61j8
private theorem n1052_5_30j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨951077,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_6_60j10 n1052_6_61j10
private theorem n1052_8_248j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨2434765591,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_248v (by simp) n1052_8_248t7
private theorem n1052_8_248j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨2434765591,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_248v (by simp) n1052_8_248t8
private theorem n1052_8_248j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨2434765591,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_248v (by simp) n1052_8_248t10
private theorem n1052_8_249j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434765591,5662310400,by decide,by decide⟩ : ℚ) (⟨11272097,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_249v (by simp) n1052_8_249t7
private theorem n1052_8_249j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434765591,5662310400,by decide,by decide⟩ : ℚ) (⟨11272097,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_249v (by simp) n1052_8_249t8
private theorem n1052_8_249j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434765591,5662310400,by decide,by decide⟩ : ℚ) (⟨11272097,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_249v (by simp) n1052_8_249t10
private theorem n1052_7_124j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨11272097,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_248j7 n1052_8_249j7
private theorem n1052_7_124j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨11272097,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_8_248j8 n1052_8_249j8
private theorem n1052_7_124j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨11272097,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_8_248j10 n1052_8_249j10
private theorem n1052_8_250j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11272097,26214400,by decide,by decide⟩ : ℚ) (⟨2434779197,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_250v (by simp) n1052_8_250t7
private theorem n1052_8_250j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11272097,26214400,by decide,by decide⟩ : ℚ) (⟨2434779197,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_250v (by simp) n1052_8_250t8
private theorem n1052_8_250j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11272097,26214400,by decide,by decide⟩ : ℚ) (⟨2434779197,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_250v (by simp) n1052_8_250t10
private theorem n1052_8_251j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434779197,5662310400,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_251v (by simp) n1052_8_251t8
private theorem n1052_8_251j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434779197,5662310400,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_251v (by simp) n1052_8_251t10
private theorem n1052_9_502j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434779197,5662310400,by decide,by decide⟩ : ℚ) (⟨721416859,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_502v (by simp) n1052_9_502t7
private theorem n1052_9_503j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨721416859,1677721600,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_503v (by simp) n1052_9_503t7
private theorem n1052_8_251j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434779197,5662310400,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_9_502j7 n1052_9_503j7
private theorem n1052_7_125j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11272097,26214400,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_250j7 n1052_8_251j7
private theorem n1052_7_125j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11272097,26214400,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_8_250j8 n1052_8_251j8
private theorem n1052_7_125j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨11272097,26214400,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_8_250j10 n1052_8_251j10
private theorem n1052_6_62j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_124j7 n1052_7_125j7
private theorem n1052_6_62j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_124j8 n1052_7_125j8
private theorem n1052_6_62j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨7608701,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_7_124j10 n1052_7_125j10
private theorem n1052_8_252j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨18035469,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_252v (by simp) n1052_8_252t8
private theorem n1052_8_252j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨18035469,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_252v (by simp) n1052_8_252t10
private theorem n1052_9_504j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨19478291671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_504v (by simp) n1052_9_504t7
private theorem n1052_9_505j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨19478291671,45298483200,by decide,by decide⟩ : ℚ) (⟨18035469,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_505v (by simp) n1052_9_505t7
private theorem n1052_8_252j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨18035469,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_9_504j7 n1052_9_505j7
private theorem n1052_8_253j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨18035469,41943040,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_253v (by simp) n1052_8_253t8
private theorem n1052_9_506j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨18035469,41943040,by decide,by decide⟩ : ℚ) (⟨19478319101,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_506v (by simp) n1052_9_506t7
private theorem n1052_9_506j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨18035469,41943040,by decide,by decide⟩ : ℚ) (⟨19478319101,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_506v (by simp) n1052_9_506t10
private theorem n1052_9_507j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨19478319101,45298483200,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_507v (by simp) n1052_9_507t7
private theorem n1052_9_507j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨19478319101,45298483200,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_507v (by simp) n1052_9_507t10
private theorem n1052_8_253j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨18035469,41943040,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_9_506j7 n1052_9_507j7
private theorem n1052_8_253j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨18035469,41943040,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_9_506j10 n1052_9_507j10
private theorem n1052_7_126j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_252j7 n1052_8_253j7
private theorem n1052_7_126j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_8_252j8 n1052_8_253j8
private theorem n1052_7_126j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨304348897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_8_252j10 n1052_8_253j10
private theorem n1052_7_127j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304348897,707788800,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_7_127v (by simp) n1052_7_127t8
private theorem n1052_9_508j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304348897,707788800,by decide,by decide⟩ : ℚ) (⟨144283981,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_508v (by simp) n1052_9_508t7
private theorem n1052_9_508j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304348897,707788800,by decide,by decide⟩ : ℚ) (⟨144283981,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_508v (by simp) n1052_9_508t10
private theorem n1052_9_509j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨144283981,335544320,by decide,by decide⟩ : ℚ) (⟨2434792897,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_509v (by simp) n1052_9_509t7
private theorem n1052_9_509j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨144283981,335544320,by decide,by decide⟩ : ℚ) (⟨2434792897,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_9_509v (by simp) n1052_9_509t10
private theorem n1052_8_254j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304348897,707788800,by decide,by decide⟩ : ℚ) (⟨2434792897,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_9_508j7 n1052_9_509j7
private theorem n1052_8_254j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304348897,707788800,by decide,by decide⟩ : ℚ) (⟨2434792897,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_9_508j10 n1052_9_509j10
private theorem n1052_8_255j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434792897,5662310400,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_255v (by simp) n1052_8_255t7
private theorem n1052_8_255j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨2434792897,5662310400,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1052_8_255v (by simp) n1052_8_255t10
private theorem n1052_7_127j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304348897,707788800,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_8_254j7 n1052_8_255j7
private theorem n1052_7_127j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨304348897,707788800,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_8_254j10 n1052_8_255j10
private theorem n1052_6_63j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_7_126j7 n1052_7_127j7
private theorem n1052_6_63j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_7_126j8 n1052_7_127j8
private theorem n1052_6_63j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨7608701,17694720,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_7_126j10 n1052_7_127j10
private theorem n1052_5_31j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_6_62j7 n1052_6_63j7
private theorem n1052_5_31j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_6_62j8 n1052_6_63j8
private theorem n1052_5_31j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨951077,2211840,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_6_62j10 n1052_6_63j10
private theorem n1052_4_15j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_5_30j7 n1052_5_31j7
private theorem n1052_4_15j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_5_30j8 n1052_5_31j8
private theorem n1052_4_15j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨594397,1382400,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_5_30j10 n1052_5_31j10
private theorem n1052_3_7j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_4_14j7 n1052_4_15j7
private theorem n1052_3_7j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_4_14j8 n1052_4_15j8
private theorem n1052_3_7j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨74287,172800,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_4_14j10 n1052_4_15j10
private theorem n1052_2_3j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_3_6j7 n1052_3_7j7
private theorem n1052_2_3j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_3_6j8 n1052_3_7j8
private theorem n1052_2_3j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨58,135,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_3_6j10 n1052_3_7j10
private theorem n1052_1_1j5 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1052_2_2j5 n1052_2_3j5
private theorem n1052_1_1j6 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1052_2_2j6 n1052_2_3j6
private theorem n1052_1_1j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_2_2j7 n1052_2_3j7
private theorem n1052_1_1j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_2_2j8 n1052_2_3j8
private theorem n1052_1_1j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨463,1080,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_2_2j10 n1052_2_3j10
private theorem n1052_0_0j5 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1052_1_0j5 n1052_1_1j5
private theorem n1052_0_0j6 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1052_1_0j6 n1052_1_1j6
private theorem n1052_0_0j7 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1052_1_0j7 n1052_1_1j7
private theorem n1052_0_0j8 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1052_1_0j8 n1052_1_1j8
private theorem n1052_0_0j10 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1052_1_0j10 n1052_1_1j10
private theorem n1052_0_0j4 : SpanFeatureComponent (atomOwner ⟨1052,by decide⟩) 85 (⟨1151,2700,by decide,by decide⟩ : ℚ) (⟨43,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion92.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1052_valid endpointValue1053_valid endpointPass1052_4
theorem atomReplay1052 : Numerics.SpanFeatureBounds (atomOwner ⟨1052,by decide⟩) (atomSpan ⟨1052,by decide⟩) (atomLeft ⟨1052,by decide⟩) (atomRight ⟨1052,by decide⟩) := by
  have hs : atomSpan ⟨1052,by decide⟩ = 85 := by decide +kernel
  have hl : atomLeft ⟨1052,by decide⟩ = (⟨1151,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1052,by decide⟩ = (⟨43,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1052_0_0j0
  · exact n1052_0_0j1
  · exact n1052_0_0j2
  · exact n1052_0_0j3
  · exact n1052_0_0j4
  · exact n1052_0_0j5
  · exact n1052_0_0j6
  · exact n1052_0_0j7
  · exact n1052_0_0j8
  · exact n1052_0_0j9
  · exact n1052_0_0j10
private theorem n1053_0_0j0 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_0_0v (by simp) n1053_0_0t0
private theorem n1053_0_0j1 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_0_0v (by simp) n1053_0_0t1
private theorem n1053_0_0j2 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_0_0v (by simp) n1053_0_0t2
private theorem n1053_0_0j3 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_0_0v (by simp) n1053_0_0t3
private theorem n1053_0_0j9 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_0_0v (by simp) n1053_0_0t9
private theorem n1053_1_0j5 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_1_0v (by simp) n1053_1_0t5
private theorem n1053_3_0j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes86) n1053_3_0v (fun _ => activeSpan86) n1053_3_0t6
private theorem n1053_7_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨304349471,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_0v (by simp) n1053_7_0t8
private theorem n1053_8_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨2434794047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_0v (by simp) n1053_8_0t7
private theorem n1053_8_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨2434794047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_0v (by simp) n1053_8_0t10
private theorem n1053_8_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434794047,5662310400,by decide,by decide⟩ : ℚ) (⟨304349471,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_1v (by simp) n1053_8_1t10
private theorem n1053_9_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434794047,5662310400,by decide,by decide⟩ : ℚ) (⟨721420671,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_2v (by simp) n1053_9_2t7
private theorem n1053_9_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨721420671,1677721600,by decide,by decide⟩ : ℚ) (⟨304349471,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_3v (by simp) n1053_9_3t7
private theorem n1053_8_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434794047,5662310400,by decide,by decide⟩ : ℚ) (⟨304349471,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_9_2j7 n1053_9_3j7
private theorem n1053_7_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨304349471,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_8_0j7 n1053_8_1j7
private theorem n1053_7_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨304349471,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_8_0j10 n1053_8_1j10
private theorem n1053_8_2j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304349471,707788800,by decide,by decide⟩ : ℚ) (⟨90177727,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_2v (by simp) n1053_8_2t8
private theorem n1053_8_2j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304349471,707788800,by decide,by decide⟩ : ℚ) (⟨90177727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_2v (by simp) n1053_8_2t10
private theorem n1053_9_4j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304349471,707788800,by decide,by decide⟩ : ℚ) (⟨19478376451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_4v (by simp) n1053_9_4t7
private theorem n1053_9_5j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨19478376451,45298483200,by decide,by decide⟩ : ℚ) (⟨90177727,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_5v (by simp) n1053_9_5t7
private theorem n1053_8_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304349471,707788800,by decide,by decide⟩ : ℚ) (⟨90177727,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_9_4j7 n1053_9_5j7
private theorem n1053_8_3j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90177727,209715200,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_3v (by simp) n1053_8_3t8
private theorem n1053_8_3j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90177727,209715200,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_3v (by simp) n1053_8_3t10
private theorem n1053_9_6j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90177727,209715200,by decide,by decide⟩ : ℚ) (⟨19478403881,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_6v (by simp) n1053_9_6t7
private theorem n1053_9_7j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨19478403881,45298483200,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_7v (by simp) n1053_9_7t7
private theorem n1053_8_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90177727,209715200,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_9_6j7 n1053_9_7j7
private theorem n1053_7_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304349471,707788800,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_8_2j7 n1053_8_3j7
private theorem n1053_7_1j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304349471,707788800,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_8_2j8 n1053_8_3j8
private theorem n1053_7_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304349471,707788800,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_8_2j10 n1053_8_3j10
private theorem n1053_6_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_0j7 n1053_7_1j7
private theorem n1053_6_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_7_0j8 n1053_7_1j8
private theorem n1053_6_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨38043791,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_7_0j10 n1053_7_1j10
private theorem n1053_8_4j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨2434807747,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_4v (by simp) n1053_8_4t8
private theorem n1053_8_4j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨2434807747,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_4v (by simp) n1053_8_4t10
private theorem n1053_9_8j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨721423717,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_8v (by simp) n1053_9_8t7
private theorem n1053_9_9j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨721423717,1677721600,by decide,by decide⟩ : ℚ) (⟨2434807747,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_9v (by simp) n1053_9_9t7
private theorem n1053_8_4j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨2434807747,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_9_8j7 n1053_9_9j7
private theorem n1053_8_5j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434807747,5662310400,by decide,by decide⟩ : ℚ) (⟨11272287,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_5v (by simp) n1053_8_5t7
private theorem n1053_8_5j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434807747,5662310400,by decide,by decide⟩ : ℚ) (⟨11272287,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_5v (by simp) n1053_8_5t8
private theorem n1053_8_5j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434807747,5662310400,by decide,by decide⟩ : ℚ) (⟨11272287,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_5v (by simp) n1053_8_5t10
private theorem n1053_7_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨11272287,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_8_4j7 n1053_8_5j7
private theorem n1053_7_2j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨11272287,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_8_4j8 n1053_8_5j8
private theorem n1053_7_2j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨11272287,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_8_4j10 n1053_8_5j10
private theorem n1053_8_6j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11272287,26214400,by decide,by decide⟩ : ℚ) (⟨2434821353,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_6v (by simp) n1053_8_6t7
private theorem n1053_8_6j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11272287,26214400,by decide,by decide⟩ : ℚ) (⟨2434821353,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_6v (by simp) n1053_8_6t8
private theorem n1053_8_6j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11272287,26214400,by decide,by decide⟩ : ℚ) (⟨2434821353,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_6v (by simp) n1053_8_6t10
private theorem n1053_8_7j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434821353,5662310400,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_7v (by simp) n1053_8_7t7
private theorem n1053_8_7j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434821353,5662310400,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_7v (by simp) n1053_8_7t8
private theorem n1053_8_7j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2434821353,5662310400,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_7v (by simp) n1053_8_7t10
private theorem n1053_7_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11272287,26214400,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_8_6j7 n1053_8_7j7
private theorem n1053_7_3j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11272287,26214400,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_8_6j8 n1053_8_7j8
private theorem n1053_7_3j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11272287,26214400,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_8_6j10 n1053_8_7j10
private theorem n1053_6_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_2j7 n1053_7_3j7
private theorem n1053_6_1j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_7_2j8 n1053_7_3j8
private theorem n1053_6_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38043791,88473600,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_7_2j10 n1053_7_3j10
private theorem n1053_5_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_0j7 n1053_6_1j7
private theorem n1053_5_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_0j8 n1053_6_1j8
private theorem n1053_5_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨4755527,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_6_0j10 n1053_6_1j10
private theorem n1053_7_4j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨304356259,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_4v (by simp) n1053_7_4t8
private theorem n1053_7_4j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨304356259,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_4v (by simp) n1053_7_4t10
private theorem n1053_8_8j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨90179237,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_8v (by simp) n1053_8_8t7
private theorem n1053_8_9j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90179237,209715200,by decide,by decide⟩ : ℚ) (⟨304356259,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_9v (by simp) n1053_8_9t7
private theorem n1053_7_4j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨304356259,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_8_8j7 n1053_8_9j7
private theorem n1053_7_5j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304356259,707788800,by decide,by decide⟩ : ℚ) (⟨1409071,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_5v (by simp) n1053_7_5t7
private theorem n1053_7_5j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304356259,707788800,by decide,by decide⟩ : ℚ) (⟨1409071,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_5v (by simp) n1053_7_5t8
private theorem n1053_7_5j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304356259,707788800,by decide,by decide⟩ : ℚ) (⟨1409071,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_5v (by simp) n1053_7_5t10
private theorem n1053_6_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨1409071,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_4j7 n1053_7_5j7
private theorem n1053_6_2j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨1409071,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_7_4j8 n1053_7_5j8
private theorem n1053_6_2j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨1409071,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_7_4j10 n1053_7_5j10
private theorem n1053_7_6j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409071,3276800,by decide,by decide⟩ : ℚ) (⟨304362953,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_6v (by simp) n1053_7_6t7
private theorem n1053_7_6j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409071,3276800,by decide,by decide⟩ : ℚ) (⟨304362953,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_6v (by simp) n1053_7_6t8
private theorem n1053_7_6j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409071,3276800,by decide,by decide⟩ : ℚ) (⟨304362953,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_6v (by simp) n1053_7_6t10
private theorem n1053_7_7j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304362953,707788800,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_7v (by simp) n1053_7_7t7
private theorem n1053_7_7j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304362953,707788800,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_7v (by simp) n1053_7_7t8
private theorem n1053_7_7j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304362953,707788800,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_7v (by simp) n1053_7_7t10
private theorem n1053_6_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409071,3276800,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_6j7 n1053_7_7j7
private theorem n1053_6_3j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409071,3276800,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_7_6j8 n1053_7_7j8
private theorem n1053_6_3j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409071,3276800,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_7_6j10 n1053_7_7j10
private theorem n1053_5_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_2j7 n1053_6_3j7
private theorem n1053_5_1j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_2j8 n1053_6_3j8
private theorem n1053_5_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4755527,11059200,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_6_2j10 n1053_6_3j10
private theorem n1053_4_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_0j7 n1053_5_1j7
private theorem n1053_4_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_0j8 n1053_5_1j8
private theorem n1053_4_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨594467,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_5_0j10 n1053_5_1j10
private theorem n1053_6_4j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨38047123,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_4v (by simp) n1053_6_4t10
private theorem n1053_7_8j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨11273029,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_8v (by simp) n1053_7_8t7
private theorem n1053_7_8j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨11273029,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_8v (by simp) n1053_7_8t8
private theorem n1053_7_9j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11273029,26214400,by decide,by decide⟩ : ℚ) (⟨38047123,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_9v (by simp) n1053_7_9t7
private theorem n1053_7_9j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨11273029,26214400,by decide,by decide⟩ : ℚ) (⟨38047123,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_9v (by simp) n1053_7_9t8
private theorem n1053_6_4j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨38047123,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_8j7 n1053_7_9j7
private theorem n1053_6_4j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨38047123,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_7_8j8 n1053_7_9j8
private theorem n1053_6_5j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38047123,88473600,by decide,by decide⟩ : ℚ) (⟨176151,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_5v (by simp) n1053_6_5t8
private theorem n1053_6_5j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38047123,88473600,by decide,by decide⟩ : ℚ) (⟨176151,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_5v (by simp) n1053_6_5t10
private theorem n1053_7_10j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38047123,88473600,by decide,by decide⟩ : ℚ) (⟨304382701,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_10v (by simp) n1053_7_10t7
private theorem n1053_7_11j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨304382701,707788800,by decide,by decide⟩ : ℚ) (⟨176151,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_11v (by simp) n1053_7_11t7
private theorem n1053_6_5j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38047123,88473600,by decide,by decide⟩ : ℚ) (⟨176151,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_10j7 n1053_7_11j7
private theorem n1053_5_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨176151,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_4j7 n1053_6_5j7
private theorem n1053_5_2j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨176151,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_4j8 n1053_6_5j8
private theorem n1053_5_2j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨176151,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_6_4j10 n1053_6_5j10
private theorem n1053_6_6j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176151,409600,by decide,by decide⟩ : ℚ) (⟨38050361,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_6v (by simp) n1053_6_6t7
private theorem n1053_6_6j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176151,409600,by decide,by decide⟩ : ℚ) (⟨38050361,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_6v (by simp) n1053_6_6t8
private theorem n1053_6_6j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176151,409600,by decide,by decide⟩ : ℚ) (⟨38050361,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_6v (by simp) n1053_6_6t10
private theorem n1053_6_7j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38050361,88473600,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_7v (by simp) n1053_6_7t7
private theorem n1053_6_7j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38050361,88473600,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_7v (by simp) n1053_6_7t8
private theorem n1053_6_7j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38050361,88473600,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_7v (by simp) n1053_6_7t10
private theorem n1053_5_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176151,409600,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_6j7 n1053_6_7j7
private theorem n1053_5_3j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176151,409600,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_6j8 n1053_6_7j8
private theorem n1053_5_3j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176151,409600,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_6_6j10 n1053_6_7j10
private theorem n1053_4_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_2j7 n1053_5_3j7
private theorem n1053_4_1j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_2j8 n1053_5_3j8
private theorem n1053_4_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨594467,1382400,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_5_2j10 n1053_5_3j10
private theorem n1053_3_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_0j7 n1053_4_1j7
private theorem n1053_3_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_0j8 n1053_4_1j8
private theorem n1053_3_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨74321,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_4_0j10 n1053_4_1j10
private theorem n1053_3_1j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes86) n1053_3_1v (fun _ => activeSpan86) n1053_3_1t6
private theorem n1053_5_4j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨4757131,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_4v (by simp) n1053_5_4t10
private theorem n1053_6_8j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨1409429,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_8v (by simp) n1053_6_8t7
private theorem n1053_6_8j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨1409429,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_8v (by simp) n1053_6_8t8
private theorem n1053_6_9j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409429,3276800,by decide,by decide⟩ : ℚ) (⟨4757131,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_9v (by simp) n1053_6_9t7
private theorem n1053_6_9j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1409429,3276800,by decide,by decide⟩ : ℚ) (⟨4757131,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_9v (by simp) n1053_6_9t8
private theorem n1053_5_4j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨4757131,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_8j7 n1053_6_9j7
private theorem n1053_5_4j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨4757131,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_8j8 n1053_6_9j8
private theorem n1053_5_5j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4757131,11059200,by decide,by decide⟩ : ℚ) (⟨22027,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_5v (by simp) n1053_5_5t7
private theorem n1053_5_5j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4757131,11059200,by decide,by decide⟩ : ℚ) (⟨22027,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_5v (by simp) n1053_5_5t8
private theorem n1053_5_5j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4757131,11059200,by decide,by decide⟩ : ℚ) (⟨22027,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_5v (by simp) n1053_5_5t10
private theorem n1053_4_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨22027,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_4j7 n1053_5_5j7
private theorem n1053_4_2j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨22027,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_4j8 n1053_5_5j8
private theorem n1053_4_2j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨22027,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_5_4j10 n1053_5_5j10
private theorem n1053_5_6j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22027,51200,by decide,by decide⟩ : ℚ) (⟨4758641,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_6v (by simp) n1053_5_6t7
private theorem n1053_5_6j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22027,51200,by decide,by decide⟩ : ℚ) (⟨4758641,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_6v (by simp) n1053_5_6t8
private theorem n1053_5_6j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22027,51200,by decide,by decide⟩ : ℚ) (⟨4758641,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_6v (by simp) n1053_5_6t10
private theorem n1053_5_7j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4758641,11059200,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_7v (by simp) n1053_5_7t7
private theorem n1053_5_7j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4758641,11059200,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_7v (by simp) n1053_5_7t8
private theorem n1053_5_7j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4758641,11059200,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_7v (by simp) n1053_5_7t10
private theorem n1053_4_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22027,51200,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_6j7 n1053_5_7j7
private theorem n1053_4_3j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22027,51200,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_6j8 n1053_5_7j8
private theorem n1053_4_3j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22027,51200,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_5_6j10 n1053_5_7j10
private theorem n1053_3_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_2j7 n1053_4_3j7
private theorem n1053_3_1j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_2j8 n1053_4_3j8
private theorem n1053_3_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74321,172800,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_4_2j10 n1053_4_3j10
private theorem n1053_2_0j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1053_3_0j6 n1053_3_1j6
private theorem n1053_2_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_3_0j7 n1053_3_1j7
private theorem n1053_2_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_3_0j8 n1053_3_1j8
private theorem n1053_2_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨581,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_3_0j10 n1053_3_1j10
private theorem n1053_2_1j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes86) n1053_2_1v (fun _ => activeSpan86) n1053_2_1t6
private theorem n1053_4_4j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨595207,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_4v (by simp) n1053_4_4t10
private theorem n1053_5_8j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨176317,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_8v (by simp) n1053_5_8t7
private theorem n1053_5_8j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨176317,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_8v (by simp) n1053_5_8t8
private theorem n1053_5_9j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176317,409600,by decide,by decide⟩ : ℚ) (⟨595207,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_9v (by simp) n1053_5_9t7
private theorem n1053_5_9j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨176317,409600,by decide,by decide⟩ : ℚ) (⟨595207,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_9v (by simp) n1053_5_9t8
private theorem n1053_4_4j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨595207,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_8j7 n1053_5_9j7
private theorem n1053_4_4j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨595207,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_8j8 n1053_5_9j8
private theorem n1053_4_5j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨595207,1382400,by decide,by decide⟩ : ℚ) (⟨2757,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_5v (by simp) n1053_4_5t7
private theorem n1053_4_5j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨595207,1382400,by decide,by decide⟩ : ℚ) (⟨2757,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_5v (by simp) n1053_4_5t8
private theorem n1053_4_5j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨595207,1382400,by decide,by decide⟩ : ℚ) (⟨2757,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_5v (by simp) n1053_4_5t10
private theorem n1053_3_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨2757,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_4j7 n1053_4_5j7
private theorem n1053_3_2j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨2757,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_4j8 n1053_4_5j8
private theorem n1053_3_2j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨2757,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_4_4j10 n1053_4_5j10
private theorem n1053_4_6j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2757,6400,by decide,by decide⟩ : ℚ) (⟨595853,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_6v (by simp) n1053_4_6t7
private theorem n1053_4_6j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2757,6400,by decide,by decide⟩ : ℚ) (⟨595853,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_6v (by simp) n1053_4_6t8
private theorem n1053_4_6j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2757,6400,by decide,by decide⟩ : ℚ) (⟨595853,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_6v (by simp) n1053_4_6t10
private theorem n1053_4_7j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨595853,1382400,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_7v (by simp) n1053_4_7t7
private theorem n1053_4_7j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨595853,1382400,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_7v (by simp) n1053_4_7t8
private theorem n1053_4_7j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨595853,1382400,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_7v (by simp) n1053_4_7t10
private theorem n1053_3_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2757,6400,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_6j7 n1053_4_7j7
private theorem n1053_3_3j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2757,6400,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_6j8 n1053_4_7j8
private theorem n1053_3_3j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2757,6400,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_4_6j10 n1053_4_7j10
private theorem n1053_2_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_3_2j7 n1053_3_3j7
private theorem n1053_2_1j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_3_2j8 n1053_3_3j8
private theorem n1053_2_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨581,1350,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_3_2j10 n1053_3_3j10
private theorem n1053_1_0j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1053_2_0j6 n1053_2_1j6
private theorem n1053_1_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_2_0j7 n1053_2_1j7
private theorem n1053_1_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_2_0j8 n1053_2_1j8
private theorem n1053_1_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨2329,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_2_0j10 n1053_2_1j10
private theorem n1053_2_2j5 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_2_2v (by simp) n1053_2_2t5
private theorem n1053_2_2j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes86) n1053_2_2v (fun _ => activeSpan86) n1053_2_2t6
private theorem n1053_3_4j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨74629,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_3_4v (by simp) n1053_3_4t10
private theorem n1053_4_8j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨22097,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_8v (by simp) n1053_4_8t7
private theorem n1053_4_8j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨22097,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_8v (by simp) n1053_4_8t8
private theorem n1053_4_9j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22097,51200,by decide,by decide⟩ : ℚ) (⟨74629,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_9v (by simp) n1053_4_9t7
private theorem n1053_4_9j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22097,51200,by decide,by decide⟩ : ℚ) (⟨74629,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_9v (by simp) n1053_4_9t8
private theorem n1053_3_4j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨74629,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_8j7 n1053_4_9j7
private theorem n1053_3_4j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨74629,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_8j8 n1053_4_9j8
private theorem n1053_3_5j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74629,172800,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_3_5v (by simp) n1053_3_5t10
private theorem n1053_4_10j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74629,172800,by decide,by decide⟩ : ℚ) (⟨597457,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_10v (by simp) n1053_4_10t7
private theorem n1053_4_10j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74629,172800,by decide,by decide⟩ : ℚ) (⟨597457,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_10v (by simp) n1053_4_10t8
private theorem n1053_4_11j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨597457,1382400,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_11v (by simp) n1053_4_11t7
private theorem n1053_4_11j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨597457,1382400,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_11v (by simp) n1053_4_11t8
private theorem n1053_3_5j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74629,172800,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_10j7 n1053_4_11j7
private theorem n1053_3_5j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74629,172800,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_10j8 n1053_4_11j8
private theorem n1053_2_2j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_3_4j7 n1053_3_5j7
private theorem n1053_2_2j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_3_4j8 n1053_3_5j8
private theorem n1053_2_2j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨173,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_3_4j10 n1053_3_5j10
private theorem n1053_2_3j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes86) n1053_2_3v (fun _ => activeSpan86) n1053_2_3t6
private theorem n1053_3_6j5 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_3_6v (by simp) n1053_3_6t5
private theorem n1053_4_12j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨598319,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_12v (by simp) n1053_4_12t7
private theorem n1053_4_12j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨598319,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_12v (by simp) n1053_4_12t8
private theorem n1053_4_12j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨598319,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_12v (by simp) n1053_4_12t10
private theorem n1053_4_13j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨598319,1382400,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_4_13v (by simp) n1053_4_13t10
private theorem n1053_5_26j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨598319,1382400,by decide,by decide⟩ : ℚ) (⟨177343,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_26v (by simp) n1053_5_26t7
private theorem n1053_5_26j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨598319,1382400,by decide,by decide⟩ : ℚ) (⟨177343,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_26v (by simp) n1053_5_26t8
private theorem n1053_5_27j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨177343,409600,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_27v (by simp) n1053_5_27t7
private theorem n1053_5_27j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨177343,409600,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_27v (by simp) n1053_5_27t8
private theorem n1053_4_13j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨598319,1382400,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_26j7 n1053_5_27j7
private theorem n1053_4_13j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨598319,1382400,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_26j8 n1053_5_27j8
private theorem n1053_3_6j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_12j7 n1053_4_13j7
private theorem n1053_3_6j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_12j8 n1053_4_13j8
private theorem n1053_3_6j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨74843,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_4_12j10 n1053_4_13j10
private theorem n1053_3_7j5 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_3_7v (by simp) n1053_3_7t5
private theorem n1053_5_28j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨4791619,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_28v (by simp) n1053_5_28t7
private theorem n1053_5_28j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨4791619,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_28v (by simp) n1053_5_28t8
private theorem n1053_5_28j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨4791619,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_28v (by simp) n1053_5_28t10
private theorem n1053_5_29j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4791619,11059200,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_5_29v (by simp) n1053_5_29t10
private theorem n1053_6_58j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4791619,11059200,by decide,by decide⟩ : ℚ) (⟨38339533,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_58v (by simp) n1053_6_58t7
private theorem n1053_6_58j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4791619,11059200,by decide,by decide⟩ : ℚ) (⟨38339533,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_58v (by simp) n1053_6_58t8
private theorem n1053_6_59j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38339533,88473600,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_59v (by simp) n1053_6_59t7
private theorem n1053_6_59j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38339533,88473600,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_59v (by simp) n1053_6_59t8
private theorem n1053_5_29j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4791619,11059200,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_58j7 n1053_6_59j7
private theorem n1053_5_29j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4791619,11059200,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_58j8 n1053_6_59j8
private theorem n1053_4_14j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_28j7 n1053_5_29j7
private theorem n1053_4_14j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_28j8 n1053_5_29j8
private theorem n1053_4_14j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨22191,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_5_28j10 n1053_5_29j10
private theorem n1053_6_60j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨38352491,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_60v (by simp) n1053_6_60t7
private theorem n1053_6_60j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨38352491,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_60v (by simp) n1053_6_60t8
private theorem n1053_6_60j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨38352491,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_60v (by simp) n1053_6_60t10
private theorem n1053_6_61j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38352491,88473600,by decide,by decide⟩ : ℚ) (⟨4794857,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_61v (by simp) n1053_6_61t7
private theorem n1053_6_61j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38352491,88473600,by decide,by decide⟩ : ℚ) (⟨4794857,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_61v (by simp) n1053_6_61t8
private theorem n1053_6_61j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨38352491,88473600,by decide,by decide⟩ : ℚ) (⟨4794857,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_6_61v (by simp) n1053_6_61t10
private theorem n1053_5_30j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨4794857,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_60j7 n1053_6_61j7
private theorem n1053_5_30j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨4794857,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_60j8 n1053_6_61j8
private theorem n1053_5_30j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨4794857,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_6_60j10 n1053_6_61j10
private theorem n1053_7_124j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨306896059,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_124v (by simp) n1053_7_124t7
private theorem n1053_7_124j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨306896059,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_124v (by simp) n1053_7_124t8
private theorem n1053_7_124j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨306896059,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_124v (by simp) n1053_7_124t10
private theorem n1053_7_125j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306896059,707788800,by decide,by decide⟩ : ℚ) (⟨1420931,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_125v (by simp) n1053_7_125t7
private theorem n1053_7_125j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306896059,707788800,by decide,by decide⟩ : ℚ) (⟨1420931,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_125v (by simp) n1053_7_125t8
private theorem n1053_7_125j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306896059,707788800,by decide,by decide⟩ : ℚ) (⟨1420931,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_7_125v (by simp) n1053_7_125t10
private theorem n1053_6_62j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨1420931,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_124j7 n1053_7_125j7
private theorem n1053_6_62j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨1420931,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_7_124j8 n1053_7_125j8
private theorem n1053_6_62j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨1420931,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_7_124j10 n1053_7_125j10
private theorem n1053_8_252j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨2455468379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_252v (by simp) n1053_8_252t7
private theorem n1053_8_252j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨2455468379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_252v (by simp) n1053_8_252t8
private theorem n1053_8_252j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨2455468379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_252v (by simp) n1053_8_252t10
private theorem n1053_8_253j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2455468379,5662310400,by decide,by decide⟩ : ℚ) (⟨306945953,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_253v (by simp) n1053_8_253t7
private theorem n1053_8_253j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2455468379,5662310400,by decide,by decide⟩ : ℚ) (⟨306945953,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_253v (by simp) n1053_8_253t8
private theorem n1053_8_253j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2455468379,5662310400,by decide,by decide⟩ : ℚ) (⟨306945953,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_253v (by simp) n1053_8_253t10
private theorem n1053_7_126j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨306945953,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_8_252j7 n1053_8_253j7
private theorem n1053_7_126j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨306945953,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_8_252j8 n1053_8_253j8
private theorem n1053_7_126j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨306945953,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_8_252j10 n1053_8_253j10
private theorem n1053_8_254j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306945953,707788800,by decide,by decide⟩ : ℚ) (⟨90950611,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_254v (by simp) n1053_8_254t8
private theorem n1053_8_254j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306945953,707788800,by decide,by decide⟩ : ℚ) (⟨90950611,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_8_254v (by simp) n1053_8_254t10
private theorem n1053_9_508j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306945953,707788800,by decide,by decide⟩ : ℚ) (⟨19644936859,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_508v (by simp) n1053_9_508t7
private theorem n1053_9_509j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨19644936859,45298483200,by decide,by decide⟩ : ℚ) (⟨90950611,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_509v (by simp) n1053_9_509t7
private theorem n1053_8_254j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306945953,707788800,by decide,by decide⟩ : ℚ) (⟨90950611,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_9_508j7 n1053_9_509j7
private theorem n1053_9_510j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90950611,209715200,by decide,by decide⟩ : ℚ) (⟨19645726337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_510v (by simp) n1053_9_510t7
private theorem n1053_9_510j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90950611,209715200,by decide,by decide⟩ : ℚ) (⟨19645726337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_510v (by simp) n1053_9_510t8
private theorem n1053_9_510j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90950611,209715200,by decide,by decide⟩ : ℚ) (⟨19645726337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_510v (by simp) n1053_9_510t10
private theorem n1053_9_511j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨19645726337,45298483200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_511v (by simp) n1053_9_511t7
private theorem n1053_9_511j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨19645726337,45298483200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_511v (by simp) n1053_9_511t8
private theorem n1053_9_511j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨19645726337,45298483200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1053_9_511v (by simp) n1053_9_511t10
private theorem n1053_8_255j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90950611,209715200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_9_510j7 n1053_9_511j7
private theorem n1053_8_255j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90950611,209715200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_9_510j8 n1053_9_511j8
private theorem n1053_8_255j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨90950611,209715200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_9_510j10 n1053_9_511j10
private theorem n1053_7_127j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306945953,707788800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_8_254j7 n1053_8_255j7
private theorem n1053_7_127j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306945953,707788800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_8_254j8 n1053_8_255j8
private theorem n1053_7_127j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨306945953,707788800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_8_254j10 n1053_8_255j10
private theorem n1053_6_63j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_7_126j7 n1053_7_127j7
private theorem n1053_6_63j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_7_126j8 n1053_7_127j8
private theorem n1053_6_63j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨1420931,3276800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_7_126j10 n1053_7_127j10
private theorem n1053_5_31j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_6_62j7 n1053_6_63j7
private theorem n1053_5_31j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_6_62j8 n1053_6_63j8
private theorem n1053_5_31j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨4794857,11059200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_6_62j10 n1053_6_63j10
private theorem n1053_4_15j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_5_30j7 n1053_5_31j7
private theorem n1053_4_15j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_5_30j8 n1053_5_31j8
private theorem n1053_4_15j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨22191,51200,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_5_30j10 n1053_5_31j10
private theorem n1053_3_7j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_4_14j7 n1053_4_15j7
private theorem n1053_3_7j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_4_14j8 n1053_4_15j8
private theorem n1053_3_7j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨74843,172800,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_4_14j10 n1053_4_15j10
private theorem n1053_2_3j5 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1053_3_6j5 n1053_3_7j5
private theorem n1053_2_3j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_3_6j7 n1053_3_7j7
private theorem n1053_2_3j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_3_6j8 n1053_3_7j8
private theorem n1053_2_3j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨173,400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_3_6j10 n1053_3_7j10
private theorem n1053_1_1j5 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1053_2_2j5 n1053_2_3j5
private theorem n1053_1_1j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1053_2_2j6 n1053_2_3j6
private theorem n1053_1_1j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_2_2j7 n1053_2_3j7
private theorem n1053_1_1j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_2_2j8 n1053_2_3j8
private theorem n1053_1_1j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨2329,5400,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_2_2j10 n1053_2_3j10
private theorem n1053_0_0j5 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1053_1_0j5 n1053_1_1j5
private theorem n1053_0_0j6 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1053_1_0j6 n1053_1_1j6
private theorem n1053_0_0j7 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1053_1_0j7 n1053_1_1j7
private theorem n1053_0_0j8 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1053_1_0j8 n1053_1_1j8
private theorem n1053_0_0j10 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1053_1_0j10 n1053_1_1j10
private theorem n1053_0_0j4 : SpanFeatureComponent (atomOwner ⟨1053,by decide⟩) 86 (⟨43,100,by decide,by decide⟩ : ℚ) (⟨1171,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion93.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1053_valid endpointValue1054_valid endpointPass1053_4
theorem atomReplay1053 : Numerics.SpanFeatureBounds (atomOwner ⟨1053,by decide⟩) (atomSpan ⟨1053,by decide⟩) (atomLeft ⟨1053,by decide⟩) (atomRight ⟨1053,by decide⟩) := by
  have hs : atomSpan ⟨1053,by decide⟩ = 86 := by decide +kernel
  have hl : atomLeft ⟨1053,by decide⟩ = (⟨43,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1053,by decide⟩ = (⟨1171,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1053_0_0j0
  · exact n1053_0_0j1
  · exact n1053_0_0j2
  · exact n1053_0_0j3
  · exact n1053_0_0j4
  · exact n1053_0_0j5
  · exact n1053_0_0j6
  · exact n1053_0_0j7
  · exact n1053_0_0j8
  · exact n1053_0_0j9
  · exact n1053_0_0j10
private theorem n1054_0_0j0 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_0_0v (by simp) n1054_0_0t0
private theorem n1054_0_0j1 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_0_0v (by simp) n1054_0_0t1
private theorem n1054_0_0j2 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_0_0v (by simp) n1054_0_0t2
private theorem n1054_0_0j3 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_0_0v (by simp) n1054_0_0t3
private theorem n1054_0_0j5 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_0_0v (by simp) n1054_0_0t5
private theorem n1054_0_0j9 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_0_0v (by simp) n1054_0_0t9
private theorem n1054_1_0j6 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes86) n1054_1_0v (fun _ => activeSpan86) n1054_1_0t6
private theorem n1054_8_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨727648621,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_0v (by simp) n1054_8_0t7
private theorem n1054_8_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨727648621,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_0v (by simp) n1054_8_0t8
private theorem n1054_8_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨727648621,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_0v (by simp) n1054_8_0t10
private theorem n1054_8_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨727648621,1677721600,by decide,by decide⟩ : ℚ) (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_1v (by simp) n1054_8_1t7
private theorem n1054_8_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨727648621,1677721600,by decide,by decide⟩ : ℚ) (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_1v (by simp) n1054_8_1t8
private theorem n1054_8_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨727648621,1677721600,by decide,by decide⟩ : ℚ) (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_1v (by simp) n1054_8_1t10
private theorem n1054_7_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_8_0j7 n1054_8_1j7
private theorem n1054_7_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_8_0j8 n1054_8_1j8
private theorem n1054_7_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_8_0j10 n1054_8_1j10
private theorem n1054_7_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) (⟨11370189,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_1v (by simp) n1054_7_1t8
private theorem n1054_7_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) (⟨11370189,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_1v (by simp) n1054_7_1t10
private theorem n1054_8_2j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) (⟨19647296101,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_2v (by simp) n1054_8_2t7
private theorem n1054_8_3j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨19647296101,45298483200,by decide,by decide⟩ : ℚ) (⟨11370189,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_8_3v (by simp) n1054_8_3t7
private theorem n1054_7_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2455863103,5662310400,by decide,by decide⟩ : ℚ) (⟨11370189,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_8_2j7 n1054_8_3j7
private theorem n1054_6_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨11370189,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_7_0j7 n1054_7_1j7
private theorem n1054_6_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨11370189,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_7_0j8 n1054_7_1j8
private theorem n1054_6_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨11370189,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_7_0j10 n1054_7_1j10
private theorem n1054_7_2j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨11370189,26214400,by decide,by decide⟩ : ℚ) (⟨2456058149,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_2v (by simp) n1054_7_2t7
private theorem n1054_7_2j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨11370189,26214400,by decide,by decide⟩ : ℚ) (⟨2456058149,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_2v (by simp) n1054_7_2t8
private theorem n1054_7_2j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨11370189,26214400,by decide,by decide⟩ : ℚ) (⟨2456058149,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_2v (by simp) n1054_7_2t10
private theorem n1054_7_3j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2456058149,5662310400,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_3v (by simp) n1054_7_3t7
private theorem n1054_7_3j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2456058149,5662310400,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_3v (by simp) n1054_7_3t8
private theorem n1054_7_3j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2456058149,5662310400,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_7_3v (by simp) n1054_7_3t10
private theorem n1054_6_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨11370189,26214400,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_7_2j7 n1054_7_3j7
private theorem n1054_6_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨11370189,26214400,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_7_2j8 n1054_7_3j8
private theorem n1054_6_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨11370189,26214400,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_7_2j10 n1054_7_3j10
private theorem n1054_5_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_6_0j7 n1054_6_1j7
private theorem n1054_5_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_6_0j8 n1054_6_1j8
private theorem n1054_5_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨38377423,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_6_0j10 n1054_6_1j10
private theorem n1054_6_2j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38377423,88473600,by decide,by decide⟩ : ℚ) (⟨307043461,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_6_2v (by simp) n1054_6_2t7
private theorem n1054_6_2j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38377423,88473600,by decide,by decide⟩ : ℚ) (⟨307043461,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_6_2v (by simp) n1054_6_2t8
private theorem n1054_6_2j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38377423,88473600,by decide,by decide⟩ : ℚ) (⟨307043461,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_6_2v (by simp) n1054_6_2t10
private theorem n1054_6_3j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨307043461,707788800,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_6_3v (by simp) n1054_6_3t7
private theorem n1054_6_3j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨307043461,707788800,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_6_3v (by simp) n1054_6_3t8
private theorem n1054_6_3j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨307043461,707788800,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_6_3v (by simp) n1054_6_3t10
private theorem n1054_5_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38377423,88473600,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_6_2j7 n1054_6_3j7
private theorem n1054_5_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38377423,88473600,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_6_2j8 n1054_6_3j8
private theorem n1054_5_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38377423,88473600,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_6_2j10 n1054_6_3j10
private theorem n1054_4_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_5_0j7 n1054_5_1j7
private theorem n1054_4_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_5_0j8 n1054_5_1j8
private theorem n1054_4_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨177701,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_5_0j10 n1054_5_1j10
private theorem n1054_5_2j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨177701,409600,by decide,by decide⟩ : ℚ) (⟨38389301,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_5_2v (by simp) n1054_5_2t7
private theorem n1054_5_2j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨177701,409600,by decide,by decide⟩ : ℚ) (⟨38389301,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_5_2v (by simp) n1054_5_2t8
private theorem n1054_5_2j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨177701,409600,by decide,by decide⟩ : ℚ) (⟨38389301,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_5_2v (by simp) n1054_5_2t10
private theorem n1054_5_3j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38389301,88473600,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_5_3v (by simp) n1054_5_3t7
private theorem n1054_5_3j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38389301,88473600,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_5_3v (by simp) n1054_5_3t8
private theorem n1054_5_3j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨38389301,88473600,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_5_3v (by simp) n1054_5_3t10
private theorem n1054_4_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨177701,409600,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_5_2j7 n1054_5_3j7
private theorem n1054_4_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨177701,409600,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_5_2j8 n1054_5_3j8
private theorem n1054_4_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨177701,409600,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_5_2j10 n1054_5_3j10
private theorem n1054_3_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_4_0j7 n1054_4_1j7
private theorem n1054_3_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_4_0j8 n1054_4_1j8
private theorem n1054_3_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨599923,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_4_0j10 n1054_4_1j10
private theorem n1054_4_2j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨599923,1382400,by decide,by decide⟩ : ℚ) (⟨4800781,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_4_2v (by simp) n1054_4_2t7
private theorem n1054_4_2j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨599923,1382400,by decide,by decide⟩ : ℚ) (⟨4800781,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_4_2v (by simp) n1054_4_2t8
private theorem n1054_4_2j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨599923,1382400,by decide,by decide⟩ : ℚ) (⟨4800781,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_4_2v (by simp) n1054_4_2t10
private theorem n1054_4_3j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨4800781,11059200,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_4_3v (by simp) n1054_4_3t7
private theorem n1054_4_3j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨4800781,11059200,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_4_3v (by simp) n1054_4_3t8
private theorem n1054_4_3j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨4800781,11059200,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_4_3v (by simp) n1054_4_3t10
private theorem n1054_3_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨599923,1382400,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_4_2j7 n1054_4_3j7
private theorem n1054_3_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨599923,1382400,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_4_2j8 n1054_4_3j8
private theorem n1054_3_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨599923,1382400,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_4_2j10 n1054_4_3j10
private theorem n1054_2_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_3_0j7 n1054_3_1j7
private theorem n1054_2_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_3_0j8 n1054_3_1j8
private theorem n1054_2_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2779,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_3_0j10 n1054_3_1j10
private theorem n1054_3_2j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2779,6400,by decide,by decide⟩ : ℚ) (⟨600569,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_3_2v (by simp) n1054_3_2t7
private theorem n1054_3_2j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2779,6400,by decide,by decide⟩ : ℚ) (⟨600569,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_3_2v (by simp) n1054_3_2t8
private theorem n1054_3_2j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2779,6400,by decide,by decide⟩ : ℚ) (⟨600569,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_3_2v (by simp) n1054_3_2t10
private theorem n1054_3_3j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨600569,1382400,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_3_3v (by simp) n1054_3_3t7
private theorem n1054_3_3j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨600569,1382400,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_3_3v (by simp) n1054_3_3t8
private theorem n1054_3_3j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨600569,1382400,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_3_3v (by simp) n1054_3_3t10
private theorem n1054_2_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2779,6400,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_3_2j7 n1054_3_3j7
private theorem n1054_2_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2779,6400,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_3_2j8 n1054_3_3j8
private theorem n1054_2_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2779,6400,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_3_2j10 n1054_3_3j10
private theorem n1054_1_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_2_0j7 n1054_2_1j7
private theorem n1054_1_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_2_0j8 n1054_2_1j8
private theorem n1054_1_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨2347,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_2_0j10 n1054_2_1j10
private theorem n1054_1_1j6 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2347,5400,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes86) n1054_1_1v (fun _ => activeSpan86) n1054_1_1t6
private theorem n1054_1_1j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2347,5400,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_1_1v (by simp) n1054_1_1t7
private theorem n1054_1_1j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2347,5400,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_1_1v (by simp) n1054_1_1t8
private theorem n1054_1_1j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨2347,5400,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1054_1_1v (by simp) n1054_1_1t10
private theorem n1054_0_0j6 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n1054_1_0j6 n1054_1_1j6
private theorem n1054_0_0j7 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1054_1_0j7 n1054_1_1j7
private theorem n1054_0_0j8 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1054_1_0j8 n1054_1_1j8
private theorem n1054_0_0j10 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1054_1_0j10 n1054_1_1j10
private theorem n1054_0_0j4 : SpanFeatureComponent (atomOwner ⟨1054,by decide⟩) 86 (⟨1171,2700,by decide,by decide⟩ : ℚ) (⟨87,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion93.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1054_valid endpointValue1055_valid endpointPass1054_4
theorem atomReplay1054 : Numerics.SpanFeatureBounds (atomOwner ⟨1054,by decide⟩) (atomSpan ⟨1054,by decide⟩) (atomLeft ⟨1054,by decide⟩) (atomRight ⟨1054,by decide⟩) := by
  have hs : atomSpan ⟨1054,by decide⟩ = 86 := by decide +kernel
  have hl : atomLeft ⟨1054,by decide⟩ = (⟨1171,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1054,by decide⟩ = (⟨87,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1054_0_0j0
  · exact n1054_0_0j1
  · exact n1054_0_0j2
  · exact n1054_0_0j3
  · exact n1054_0_0j4
  · exact n1054_0_0j5
  · exact n1054_0_0j6
  · exact n1054_0_0j7
  · exact n1054_0_0j8
  · exact n1054_0_0j9
  · exact n1054_0_0j10
private theorem n1055_0_0j0 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_0_0v (by simp) n1055_0_0t0
private theorem n1055_0_0j1 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_0_0v (by simp) n1055_0_0t1
private theorem n1055_0_0j2 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_0_0v (by simp) n1055_0_0t2
private theorem n1055_0_0j3 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_0_0v (by simp) n1055_0_0t3
private theorem n1055_0_0j6 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes87) n1055_0_0v (fun _ => activeSpan87) n1055_0_0t6
private theorem n1055_0_0j9 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_0_0v (by simp) n1055_0_0t9
private theorem n1055_1_0j5 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨2351,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_1_0v (by simp) n1055_1_0t5
private theorem n1055_1_0j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨2351,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_1_0v (by simp) n1055_1_0t7
private theorem n1055_1_0j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨2351,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_1_0v (by simp) n1055_1_0t8
private theorem n1055_1_0j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨2351,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_1_0v (by simp) n1055_1_0t10
private theorem n1055_1_1j5 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_1_1v (by simp) n1055_1_1t5
private theorem n1055_3_4j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨602119,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_3_4v (by simp) n1055_3_4t7
private theorem n1055_3_4j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨602119,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_3_4v (by simp) n1055_3_4t8
private theorem n1055_3_4j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨602119,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_3_4v (by simp) n1055_3_4t10
private theorem n1055_3_5j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨602119,1382400,by decide,by decide⟩ : ℚ) (⟨2789,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_3_5v (by simp) n1055_3_5t7
private theorem n1055_3_5j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨602119,1382400,by decide,by decide⟩ : ℚ) (⟨2789,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_3_5v (by simp) n1055_3_5t8
private theorem n1055_3_5j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨602119,1382400,by decide,by decide⟩ : ℚ) (⟨2789,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_3_5v (by simp) n1055_3_5t10
private theorem n1055_2_2j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨2789,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_3_4j7 n1055_3_5j7
private theorem n1055_2_2j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨2789,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_3_4j8 n1055_3_5j8
private theorem n1055_2_2j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨2789,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_3_4j10 n1055_3_5j10
private theorem n1055_4_12j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨4820723,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_4_12v (by simp) n1055_4_12t7
private theorem n1055_4_12j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨4820723,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_4_12v (by simp) n1055_4_12t8
private theorem n1055_4_12j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨4820723,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_4_12v (by simp) n1055_4_12t10
private theorem n1055_4_13j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨4820723,11059200,by decide,by decide⟩ : ℚ) (⟨120553,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_4_13v (by simp) n1055_4_13t7
private theorem n1055_4_13j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨4820723,11059200,by decide,by decide⟩ : ℚ) (⟨120553,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_4_13v (by simp) n1055_4_13t8
private theorem n1055_4_13j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨4820723,11059200,by decide,by decide⟩ : ℚ) (⟨120553,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_4_13v (by simp) n1055_4_13t10
private theorem n1055_3_6j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨120553,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_4_12j7 n1055_4_13j7
private theorem n1055_3_6j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨120553,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_4_12j8 n1055_4_13j8
private theorem n1055_3_6j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨120553,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_4_12j10 n1055_4_13j10
private theorem n1055_5_28j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨38582731,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_5_28v (by simp) n1055_5_28t7
private theorem n1055_5_28j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨38582731,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_5_28v (by simp) n1055_5_28t8
private theorem n1055_5_28j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨38582731,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_5_28v (by simp) n1055_5_28t10
private theorem n1055_5_29j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38582731,88473600,by decide,by decide⟩ : ℚ) (⟨178651,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_5_29v (by simp) n1055_5_29t7
private theorem n1055_5_29j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38582731,88473600,by decide,by decide⟩ : ℚ) (⟨178651,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_5_29v (by simp) n1055_5_29t8
private theorem n1055_5_29j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38582731,88473600,by decide,by decide⟩ : ℚ) (⟨178651,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_5_29v (by simp) n1055_5_29t10
private theorem n1055_4_14j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨178651,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_5_28j7 n1055_5_29j7
private theorem n1055_4_14j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨178651,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_5_28j8 n1055_5_29j8
private theorem n1055_4_14j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨178651,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_5_28j10 n1055_5_29j10
private theorem n1055_6_60j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨61746559,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_6_60v (by simp) n1055_6_60t7
private theorem n1055_6_60j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨61746559,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_6_60v (by simp) n1055_6_60t8
private theorem n1055_6_60j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨61746559,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_6_60v (by simp) n1055_6_60t10
private theorem n1055_6_61j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨61746559,141557760,by decide,by decide⟩ : ℚ) (⟨38594609,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_6_61v (by simp) n1055_6_61t7
private theorem n1055_6_61j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨61746559,141557760,by decide,by decide⟩ : ℚ) (⟨38594609,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_6_61v (by simp) n1055_6_61t8
private theorem n1055_6_61j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨61746559,141557760,by decide,by decide⟩ : ℚ) (⟨38594609,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_6_61v (by simp) n1055_6_61t10
private theorem n1055_5_30j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨38594609,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_6_60j7 n1055_6_61j7
private theorem n1055_5_30j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨38594609,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_6_60j8 n1055_6_61j8
private theorem n1055_5_30j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨38594609,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_6_60j10 n1055_6_61j10
private theorem n1055_7_124j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨2470151899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_124v (by simp) n1055_7_124t7
private theorem n1055_7_124j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨2470151899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_124v (by simp) n1055_7_124t8
private theorem n1055_7_124j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨2470151899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_124v (by simp) n1055_7_124t10
private theorem n1055_7_125j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2470151899,5662310400,by decide,by decide⟩ : ℚ) (⟨11436339,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_125v (by simp) n1055_7_125t7
private theorem n1055_7_125j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2470151899,5662310400,by decide,by decide⟩ : ℚ) (⟨11436339,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_125v (by simp) n1055_7_125t8
private theorem n1055_7_125j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2470151899,5662310400,by decide,by decide⟩ : ℚ) (⟨11436339,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_125v (by simp) n1055_7_125t10
private theorem n1055_6_62j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨11436339,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_7_124j7 n1055_7_125j7
private theorem n1055_6_62j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨11436339,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_7_124j8 n1055_7_125j8
private theorem n1055_6_62j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨11436339,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_7_124j10 n1055_7_125j10
private theorem n1055_7_126j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨11436339,26214400,by decide,by decide⟩ : ℚ) (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_126v (by simp) n1055_7_126t7
private theorem n1055_7_126j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨11436339,26214400,by decide,by decide⟩ : ℚ) (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_126v (by simp) n1055_7_126t8
private theorem n1055_7_126j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨11436339,26214400,by decide,by decide⟩ : ℚ) (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_7_126v (by simp) n1055_7_126t10
private theorem n1055_8_254j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) (⟨731969171,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_8_254v (by simp) n1055_8_254t7
private theorem n1055_8_254j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) (⟨731969171,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_8_254v (by simp) n1055_8_254t8
private theorem n1055_8_254j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) (⟨731969171,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_8_254v (by simp) n1055_8_254t10
private theorem n1055_8_255j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨731969171,1677721600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_8_255v (by simp) n1055_8_255t7
private theorem n1055_8_255j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨731969171,1677721600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_8_255v (by simp) n1055_8_255t8
private theorem n1055_8_255j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨731969171,1677721600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1055_8_255v (by simp) n1055_8_255t10
private theorem n1055_7_127j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_8_254j7 n1055_8_255j7
private theorem n1055_7_127j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_8_254j8 n1055_8_255j8
private theorem n1055_7_127j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨494069389,1132462080,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_8_254j10 n1055_8_255j10
private theorem n1055_6_63j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨11436339,26214400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_7_126j7 n1055_7_127j7
private theorem n1055_6_63j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨11436339,26214400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_7_126j8 n1055_7_127j8
private theorem n1055_6_63j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨11436339,26214400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_7_126j10 n1055_7_127j10
private theorem n1055_5_31j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_6_62j7 n1055_6_63j7
private theorem n1055_5_31j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_6_62j8 n1055_6_63j8
private theorem n1055_5_31j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨38594609,88473600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_6_62j10 n1055_6_63j10
private theorem n1055_4_15j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_5_30j7 n1055_5_31j7
private theorem n1055_4_15j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_5_30j8 n1055_5_31j8
private theorem n1055_4_15j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨178651,409600,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_5_30j10 n1055_5_31j10
private theorem n1055_3_7j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_4_14j7 n1055_4_15j7
private theorem n1055_3_7j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_4_14j8 n1055_4_15j8
private theorem n1055_3_7j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨120553,276480,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_4_14j10 n1055_4_15j10
private theorem n1055_2_3j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_3_6j7 n1055_3_7j7
private theorem n1055_2_3j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_3_6j8 n1055_3_7j8
private theorem n1055_2_3j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2789,6400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_3_6j10 n1055_3_7j10
private theorem n1055_1_1j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_2_2j7 n1055_2_3j7
private theorem n1055_1_1j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_2_2j8 n1055_2_3j8
private theorem n1055_1_1j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨2351,5400,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_2_2j10 n1055_2_3j10
private theorem n1055_0_0j5 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1055_1_0j5 n1055_1_1j5
private theorem n1055_0_0j7 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  spanFeatureComponent_join n1055_1_0j7 n1055_1_1j7
private theorem n1055_0_0j8 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  spanFeatureComponent_join n1055_1_0j8 n1055_1_1j8
private theorem n1055_0_0j10 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1055_1_0j10 n1055_1_1j10
private theorem n1055_0_0j4 : SpanFeatureComponent (atomOwner ⟨1055,by decide⟩) 87 (⟨87,200,by decide,by decide⟩ : ℚ) (⟨589,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion94.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1055_valid endpointValue1056_valid endpointPass1055_4
theorem atomReplay1055 : Numerics.SpanFeatureBounds (atomOwner ⟨1055,by decide⟩) (atomSpan ⟨1055,by decide⟩) (atomLeft ⟨1055,by decide⟩) (atomRight ⟨1055,by decide⟩) := by
  have hs : atomSpan ⟨1055,by decide⟩ = 87 := by decide +kernel
  have hl : atomLeft ⟨1055,by decide⟩ = (⟨87,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1055,by decide⟩ = (⟨589,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1055_0_0j0
  · exact n1055_0_0j1
  · exact n1055_0_0j2
  · exact n1055_0_0j3
  · exact n1055_0_0j4
  · exact n1055_0_0j5
  · exact n1055_0_0j6
  · exact n1055_0_0j7
  · exact n1055_0_0j8
  · exact n1055_0_0j9
  · exact n1055_0_0j10

theorem replayPart32 : CoversIndices AtomReplayed 1024 1056 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1024 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1024
  · intro h
    exact atomReplay1025
  · intro h
    exact atomReplay1026
  · intro h
    exact atomReplay1027
  · intro h
    exact atomReplay1028
  · intro h
    exact atomReplay1029
  · intro h
    exact atomReplay1030
  · intro h
    exact atomReplay1031
  · intro h
    exact atomReplay1032
  · intro h
    exact atomReplay1033
  · intro h
    exact atomReplay1034
  · intro h
    exact atomReplay1035
  · intro h
    exact atomReplay1036
  · intro h
    exact atomReplay1037
  · intro h
    exact atomReplay1038
  · intro h
    exact atomReplay1039
  · intro h
    exact atomReplay1040
  · intro h
    exact atomReplay1041
  · intro h
    exact atomReplay1042
  · intro h
    exact atomReplay1043
  · intro h
    exact atomReplay1044
  · intro h
    exact atomReplay1045
  · intro h
    exact atomReplay1046
  · intro h
    exact atomReplay1047
  · intro h
    exact atomReplay1048
  · intro h
    exact atomReplay1049
  · intro h
    exact atomReplay1050
  · intro h
    exact atomReplay1051
  · intro h
    exact atomReplay1052
  · intro h
    exact atomReplay1053
  · intro h
    exact atomReplay1054
  · intro h
    exact atomReplay1055
end Frankl.CertificateFeature
