import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part325
import Frankl.CertificateFeatureReplay.Part323
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10400_0_0j0 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t0
private theorem n10400_0_0j1 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t1
private theorem n10400_0_0j2 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t2
private theorem n10400_0_0j3 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t3
private theorem n10400_0_0j5 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t5
private theorem n10400_0_0j6 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10400_0_0v (fun _ => activeSpan137) n10400_0_0t6
private theorem n10400_0_0j7 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t7
private theorem n10400_0_0j8 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t8
private theorem n10400_0_0j9 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10400_0_0v (by simp) n10400_0_0t9
private theorem n10400_0_0j4 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10400_valid endpointValue10401_valid endpointPass10400_4
private theorem n10400_0_0j10 : SpanFeatureComponent (atomOwner ⟨10400,by decide⟩) 137 (⟨485145253,707788800,by decide,by decide⟩ : ℚ) (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10400_valid endpointValue10401_valid endpointPass10400_10
theorem atomReplay10400 : Numerics.SpanFeatureBounds (atomOwner ⟨10400,by decide⟩) (atomSpan ⟨10400,by decide⟩) (atomLeft ⟨10400,by decide⟩) (atomRight ⟨10400,by decide⟩) := by
  have hs : atomSpan ⟨10400,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10400,by decide⟩ = (⟨485145253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10400,by decide⟩ = (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10400_0_0j0
  · exact n10400_0_0j1
  · exact n10400_0_0j2
  · exact n10400_0_0j3
  · exact n10400_0_0j4
  · exact n10400_0_0j5
  · exact n10400_0_0j6
  · exact n10400_0_0j7
  · exact n10400_0_0j8
  · exact n10400_0_0j9
  · exact n10400_0_0j10
private theorem n10401_0_0j0 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t0
private theorem n10401_0_0j1 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t1
private theorem n10401_0_0j2 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t2
private theorem n10401_0_0j3 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t3
private theorem n10401_0_0j5 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t5
private theorem n10401_0_0j6 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10401_0_0v (fun _ => activeSpan137) n10401_0_0t6
private theorem n10401_0_0j7 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t7
private theorem n10401_0_0j8 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t8
private theorem n10401_0_0j9 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10401_0_0v (by simp) n10401_0_0t9
private theorem n10401_0_0j4 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10401_valid endpointValue10402_valid endpointPass10401_4
private theorem n10401_0_0j10 : SpanFeatureComponent (atomOwner ⟨10401,by decide⟩) 137 (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10401_valid endpointValue10402_valid endpointPass10401_10
theorem atomReplay10401 : Numerics.SpanFeatureBounds (atomOwner ⟨10401,by decide⟩) (atomSpan ⟨10401,by decide⟩) (atomLeft ⟨10401,by decide⟩) (atomRight ⟨10401,by decide⟩) := by
  have hs : atomSpan ⟨10401,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10401,by decide⟩ = (⟨1149983729,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10401,by decide⟩ = (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10401_0_0j0
  · exact n10401_0_0j1
  · exact n10401_0_0j2
  · exact n10401_0_0j3
  · exact n10401_0_0j4
  · exact n10401_0_0j5
  · exact n10401_0_0j6
  · exact n10401_0_0j7
  · exact n10401_0_0j8
  · exact n10401_0_0j9
  · exact n10401_0_0j10
private theorem n10402_0_0j0 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t0
private theorem n10402_0_0j1 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t1
private theorem n10402_0_0j2 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t2
private theorem n10402_0_0j3 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t3
private theorem n10402_0_0j5 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t5
private theorem n10402_0_0j6 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10402_0_0v (fun _ => activeSpan137) n10402_0_0t6
private theorem n10402_0_0j7 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t7
private theorem n10402_0_0j8 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t8
private theorem n10402_0_0j9 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10402_0_0v (by simp) n10402_0_0t9
private theorem n10402_0_0j4 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10402_valid endpointValue10403_valid endpointPass10402_4
private theorem n10402_0_0j10 : SpanFeatureComponent (atomOwner ⟨10402,by decide⟩) 137 (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10402_valid endpointValue10403_valid endpointPass10402_10
theorem atomReplay10402 : Numerics.SpanFeatureBounds (atomOwner ⟨10402,by decide⟩) (atomSpan ⟨10402,by decide⟩) (atomLeft ⟨10402,by decide⟩) (atomRight ⟨10402,by decide⟩) := by
  have hs : atomSpan ⟨10402,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10402,by decide⟩ = (⟨3881228329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10402,by decide⟩ = (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10402_0_0j0
  · exact n10402_0_0j1
  · exact n10402_0_0j2
  · exact n10402_0_0j3
  · exact n10402_0_0j4
  · exact n10402_0_0j5
  · exact n10402_0_0j6
  · exact n10402_0_0j7
  · exact n10402_0_0j8
  · exact n10402_0_0j9
  · exact n10402_0_0j10
private theorem n10403_0_0j0 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t0
private theorem n10403_0_0j1 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t1
private theorem n10403_0_0j2 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t2
private theorem n10403_0_0j3 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t3
private theorem n10403_0_0j5 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t5
private theorem n10403_0_0j6 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10403_0_0v (fun _ => activeSpan137) n10403_0_0t6
private theorem n10403_0_0j7 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t7
private theorem n10403_0_0j8 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t8
private theorem n10403_0_0j9 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10403_0_0v (by simp) n10403_0_0t9
private theorem n10403_0_0j4 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10403_valid endpointValue10404_valid endpointPass10403_4
private theorem n10403_0_0j10 : SpanFeatureComponent (atomOwner ⟨10403,by decide⟩) 137 (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) (⟨56153,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10403_valid endpointValue10404_valid endpointPass10403_10
theorem atomReplay10403 : Numerics.SpanFeatureBounds (atomOwner ⟨10403,by decide⟩) (atomSpan ⟨10403,by decide⟩) (atomLeft ⟨10403,by decide⟩) (atomRight ⟨10403,by decide⟩) := by
  have hs : atomSpan ⟨10403,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10403,by decide⟩ = (⟨31050094033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10403,by decide⟩ = (⟨56153,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10403_0_0j0
  · exact n10403_0_0j1
  · exact n10403_0_0j2
  · exact n10403_0_0j3
  · exact n10403_0_0j4
  · exact n10403_0_0j5
  · exact n10403_0_0j6
  · exact n10403_0_0j7
  · exact n10403_0_0j8
  · exact n10403_0_0j9
  · exact n10403_0_0j10
private theorem n10404_0_0j0 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t0
private theorem n10404_0_0j1 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t1
private theorem n10404_0_0j2 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t2
private theorem n10404_0_0j3 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t3
private theorem n10404_0_0j5 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t5
private theorem n10404_0_0j6 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10404_0_0v (fun _ => activeSpan137) n10404_0_0t6
private theorem n10404_0_0j7 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t7
private theorem n10404_0_0j8 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t8
private theorem n10404_0_0j9 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10404_0_0v (by simp) n10404_0_0t9
private theorem n10404_0_0j4 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10404_valid endpointValue10405_valid endpointPass10404_4
private theorem n10404_0_0j10 : SpanFeatureComponent (atomOwner ⟨10404,by decide⟩) 137 (⟨56153,81920,by decide,by decide⟩ : ℚ) (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10404_valid endpointValue10405_valid endpointPass10404_10
theorem atomReplay10404 : Numerics.SpanFeatureBounds (atomOwner ⟨10404,by decide⟩) (atomSpan ⟨10404,by decide⟩) (atomLeft ⟨10404,by decide⟩) (atomRight ⟨10404,by decide⟩) := by
  have hs : atomSpan ⟨10404,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10404,by decide⟩ = (⟨56153,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10404,by decide⟩ = (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10404_0_0j0
  · exact n10404_0_0j1
  · exact n10404_0_0j2
  · exact n10404_0_0j3
  · exact n10404_0_0j4
  · exact n10404_0_0j5
  · exact n10404_0_0j6
  · exact n10404_0_0j7
  · exact n10404_0_0j8
  · exact n10404_0_0j9
  · exact n10404_0_0j10
private theorem n10405_0_0j0 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t0
private theorem n10405_0_0j1 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t1
private theorem n10405_0_0j2 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t2
private theorem n10405_0_0j3 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t3
private theorem n10405_0_0j5 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t5
private theorem n10405_0_0j6 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10405_0_0v (fun _ => activeSpan137) n10405_0_0t6
private theorem n10405_0_0j7 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t7
private theorem n10405_0_0j8 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t8
private theorem n10405_0_0j9 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10405_0_0v (by simp) n10405_0_0t9
private theorem n10405_0_0j4 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10405_valid endpointValue10406_valid endpointPass10405_4
private theorem n10405_0_0j10 : SpanFeatureComponent (atomOwner ⟨10405,by decide⟩) 137 (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10405_valid endpointValue10406_valid endpointPass10405_10
theorem atomReplay10405 : Numerics.SpanFeatureBounds (atomOwner ⟨10405,by decide⟩) (atomSpan ⟨10405,by decide⟩) (atomLeft ⟨10405,by decide⟩) (atomRight ⟨10405,by decide⟩) := by
  have hs : atomSpan ⟨10405,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10405,by decide⟩ = (⟨31050633167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10405,by decide⟩ = (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10405_0_0j0
  · exact n10405_0_0j1
  · exact n10405_0_0j2
  · exact n10405_0_0j3
  · exact n10405_0_0j4
  · exact n10405_0_0j5
  · exact n10405_0_0j6
  · exact n10405_0_0j7
  · exact n10405_0_0j8
  · exact n10405_0_0j9
  · exact n10405_0_0j10
private theorem n10406_0_0j0 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t0
private theorem n10406_0_0j1 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t1
private theorem n10406_0_0j2 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t2
private theorem n10406_0_0j3 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t3
private theorem n10406_0_0j5 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t5
private theorem n10406_0_0j6 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10406_0_0v (fun _ => activeSpan137) n10406_0_0t6
private theorem n10406_0_0j7 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t7
private theorem n10406_0_0j8 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t8
private theorem n10406_0_0j9 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10406_0_0v (by simp) n10406_0_0t9
private theorem n10406_0_0j4 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10406_valid endpointValue10407_valid endpointPass10406_4
private theorem n10406_0_0j10 : SpanFeatureComponent (atomOwner ⟨10406,by decide⟩) 137 (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10406_valid endpointValue10407_valid endpointPass10406_10
theorem atomReplay10406 : Numerics.SpanFeatureBounds (atomOwner ⟨10406,by decide⟩) (atomSpan ⟨10406,by decide⟩) (atomLeft ⟨10406,by decide⟩) (atomRight ⟨10406,by decide⟩) := by
  have hs : atomSpan ⟨10406,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10406,by decide⟩ = (⟨3881363111,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10406,by decide⟩ = (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10406_0_0j0
  · exact n10406_0_0j1
  · exact n10406_0_0j2
  · exact n10406_0_0j3
  · exact n10406_0_0j4
  · exact n10406_0_0j5
  · exact n10406_0_0j6
  · exact n10406_0_0j7
  · exact n10406_0_0j8
  · exact n10406_0_0j9
  · exact n10406_0_0j10
private theorem n10407_0_0j0 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t0
private theorem n10407_0_0j1 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t1
private theorem n10407_0_0j2 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t2
private theorem n10407_0_0j3 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t3
private theorem n10407_0_0j5 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t5
private theorem n10407_0_0j6 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10407_0_0v (fun _ => activeSpan137) n10407_0_0t6
private theorem n10407_0_0j7 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t7
private theorem n10407_0_0j8 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t8
private theorem n10407_0_0j9 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10407_0_0v (by simp) n10407_0_0t9
private theorem n10407_0_0j4 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10407_valid endpointValue10408_valid endpointPass10407_4
private theorem n10407_0_0j10 : SpanFeatureComponent (atomOwner ⟨10407,by decide⟩) 137 (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) (⟨485178947,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10407_valid endpointValue10408_valid endpointPass10407_10
theorem atomReplay10407 : Numerics.SpanFeatureBounds (atomOwner ⟨10407,by decide⟩) (atomSpan ⟨10407,by decide⟩) (atomLeft ⟨10407,by decide⟩) (atomRight ⟨10407,by decide⟩) := by
  have hs : atomSpan ⟨10407,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10407,by decide⟩ = (⟨1150043631,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10407,by decide⟩ = (⟨485178947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10407_0_0j0
  · exact n10407_0_0j1
  · exact n10407_0_0j2
  · exact n10407_0_0j3
  · exact n10407_0_0j4
  · exact n10407_0_0j5
  · exact n10407_0_0j6
  · exact n10407_0_0j7
  · exact n10407_0_0j8
  · exact n10407_0_0j9
  · exact n10407_0_0j10
private theorem n10408_0_0j0 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t0
private theorem n10408_0_0j1 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t1
private theorem n10408_0_0j2 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t2
private theorem n10408_0_0j3 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t3
private theorem n10408_0_0j5 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t5
private theorem n10408_0_0j6 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10408_0_0v (fun _ => activeSpan137) n10408_0_0t6
private theorem n10408_0_0j7 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t7
private theorem n10408_0_0j8 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t8
private theorem n10408_0_0j9 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10408_0_0v (by simp) n10408_0_0t9
private theorem n10408_0_0j4 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10408_valid endpointValue10409_valid endpointPass10408_4
private theorem n10408_0_0j10 : SpanFeatureComponent (atomOwner ⟨10408,by decide⟩) 137 (⟨485178947,707788800,by decide,by decide⟩ : ℚ) (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10408_valid endpointValue10409_valid endpointPass10408_10
theorem atomReplay10408 : Numerics.SpanFeatureBounds (atomOwner ⟨10408,by decide⟩) (atomSpan ⟨10408,by decide⟩) (atomLeft ⟨10408,by decide⟩) (atomRight ⟨10408,by decide⟩) := by
  have hs : atomSpan ⟨10408,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10408,by decide⟩ = (⟨485178947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10408,by decide⟩ = (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10408_0_0j0
  · exact n10408_0_0j1
  · exact n10408_0_0j2
  · exact n10408_0_0j3
  · exact n10408_0_0j4
  · exact n10408_0_0j5
  · exact n10408_0_0j6
  · exact n10408_0_0j7
  · exact n10408_0_0j8
  · exact n10408_0_0j9
  · exact n10408_0_0j10
private theorem n10409_0_0j0 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t0
private theorem n10409_0_0j1 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t1
private theorem n10409_0_0j2 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t2
private theorem n10409_0_0j3 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t3
private theorem n10409_0_0j5 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t5
private theorem n10409_0_0j6 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10409_0_0v (fun _ => activeSpan137) n10409_0_0t6
private theorem n10409_0_0j7 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t7
private theorem n10409_0_0j8 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t8
private theorem n10409_0_0j9 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10409_0_0v (by simp) n10409_0_0t9
private theorem n10409_0_0j4 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10409_valid endpointValue10410_valid endpointPass10409_4
private theorem n10409_0_0j10 : SpanFeatureComponent (atomOwner ⟨10409,by decide⟩) 137 (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) (⟨143759287,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10409_valid endpointValue10410_valid endpointPass10409_10
theorem atomReplay10409 : Numerics.SpanFeatureBounds (atomOwner ⟨10409,by decide⟩) (atomSpan ⟨10409,by decide⟩) (atomLeft ⟨10409,by decide⟩) (atomRight ⟨10409,by decide⟩) := by
  have hs : atomSpan ⟨10409,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10409,by decide⟩ = (⟨6210345719,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10409,by decide⟩ = (⟨143759287,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10409_0_0j0
  · exact n10409_0_0j1
  · exact n10409_0_0j2
  · exact n10409_0_0j3
  · exact n10409_0_0j4
  · exact n10409_0_0j5
  · exact n10409_0_0j6
  · exact n10409_0_0j7
  · exact n10409_0_0j8
  · exact n10409_0_0j9
  · exact n10409_0_0j10
private theorem n10410_0_0j0 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t0
private theorem n10410_0_0j1 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t1
private theorem n10410_0_0j2 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t2
private theorem n10410_0_0j3 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t3
private theorem n10410_0_0j5 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t5
private theorem n10410_0_0j6 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10410_0_0v (fun _ => activeSpan137) n10410_0_0t6
private theorem n10410_0_0j7 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t7
private theorem n10410_0_0j8 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t8
private theorem n10410_0_0j9 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10410_0_0v (by simp) n10410_0_0t9
private theorem n10410_0_0j4 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10410_valid endpointValue10411_valid endpointPass10410_4
private theorem n10410_0_0j10 : SpanFeatureComponent (atomOwner ⟨10410,by decide⟩) 137 (⟨143759287,209715200,by decide,by decide⟩ : ℚ) (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10410_valid endpointValue10411_valid endpointPass10410_10
theorem atomReplay10410 : Numerics.SpanFeatureBounds (atomOwner ⟨10410,by decide⟩) (atomSpan ⟨10410,by decide⟩) (atomLeft ⟨10410,by decide⟩) (atomRight ⟨10410,by decide⟩) := by
  have hs : atomSpan ⟨10410,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10410,by decide⟩ = (⟨143759287,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10410,by decide⟩ = (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10410_0_0j0
  · exact n10410_0_0j1
  · exact n10410_0_0j2
  · exact n10410_0_0j3
  · exact n10410_0_0j4
  · exact n10410_0_0j5
  · exact n10410_0_0j6
  · exact n10410_0_0j7
  · exact n10410_0_0j8
  · exact n10410_0_0j9
  · exact n10410_0_0j10
private theorem n10411_0_0j0 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t0
private theorem n10411_0_0j1 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t1
private theorem n10411_0_0j2 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t2
private theorem n10411_0_0j3 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t3
private theorem n10411_0_0j5 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t5
private theorem n10411_0_0j6 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10411_0_0v (fun _ => activeSpan137) n10411_0_0t6
private theorem n10411_0_0j7 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t7
private theorem n10411_0_0j8 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t8
private theorem n10411_0_0j9 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10411_0_0v (by simp) n10411_0_0t9
private theorem n10411_0_0j4 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10411_valid endpointValue10412_valid endpointPass10411_4
private theorem n10411_0_0j10 : SpanFeatureComponent (atomOwner ⟨10411,by decide⟩) 137 (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) (⟨60649541,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10411_valid endpointValue10412_valid endpointPass10411_10
theorem atomReplay10411 : Numerics.SpanFeatureBounds (atomOwner ⟨10411,by decide⟩) (atomSpan ⟨10411,by decide⟩) (atomLeft ⟨10411,by decide⟩) (atomRight ⟨10411,by decide⟩) := by
  have hs : atomSpan ⟨10411,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10411,by decide⟩ = (⟨31052284793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10411,by decide⟩ = (⟨60649541,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10411_0_0j0
  · exact n10411_0_0j1
  · exact n10411_0_0j2
  · exact n10411_0_0j3
  · exact n10411_0_0j4
  · exact n10411_0_0j5
  · exact n10411_0_0j6
  · exact n10411_0_0j7
  · exact n10411_0_0j8
  · exact n10411_0_0j9
  · exact n10411_0_0j10
private theorem n10412_0_0j0 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t0
private theorem n10412_0_0j1 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t1
private theorem n10412_0_0j2 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t2
private theorem n10412_0_0j3 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t3
private theorem n10412_0_0j5 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t5
private theorem n10412_0_0j6 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10412_0_0v (fun _ => activeSpan137) n10412_0_0t6
private theorem n10412_0_0j7 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t7
private theorem n10412_0_0j8 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t8
private theorem n10412_0_0j9 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10412_0_0v (by simp) n10412_0_0t9
private theorem n10412_0_0j4 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10412_valid endpointValue10413_valid endpointPass10412_4
private theorem n10412_0_0j10 : SpanFeatureComponent (atomOwner ⟨10412,by decide⟩) 137 (⟨60649541,88473600,by decide,by decide⟩ : ℚ) (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10412_valid endpointValue10413_valid endpointPass10412_10
theorem atomReplay10412 : Numerics.SpanFeatureBounds (atomOwner ⟨10412,by decide⟩) (atomSpan ⟨10412,by decide⟩) (atomLeft ⟨10412,by decide⟩) (atomRight ⟨10412,by decide⟩) := by
  have hs : atomSpan ⟨10412,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10412,by decide⟩ = (⟨60649541,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10412,by decide⟩ = (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10412_0_0j0
  · exact n10412_0_0j1
  · exact n10412_0_0j2
  · exact n10412_0_0j3
  · exact n10412_0_0j4
  · exact n10412_0_0j5
  · exact n10412_0_0j6
  · exact n10412_0_0j7
  · exact n10412_0_0j8
  · exact n10412_0_0j9
  · exact n10412_0_0j10
private theorem n10413_0_0j0 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t0
private theorem n10413_0_0j1 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t1
private theorem n10413_0_0j2 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t2
private theorem n10413_0_0j3 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t3
private theorem n10413_0_0j5 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t5
private theorem n10413_0_0j6 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10413_0_0v (fun _ => activeSpan137) n10413_0_0t6
private theorem n10413_0_0j7 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t7
private theorem n10413_0_0j8 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t8
private theorem n10413_0_0j9 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10413_0_0v (by simp) n10413_0_0t9
private theorem n10413_0_0j4 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10413_valid endpointValue10414_valid endpointPass10413_4
private theorem n10413_0_0j10 : SpanFeatureComponent (atomOwner ⟨10413,by decide⟩) 137 (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10413_valid endpointValue10414_valid endpointPass10413_10
theorem atomReplay10413 : Numerics.SpanFeatureBounds (atomOwner ⟨10413,by decide⟩) (atomSpan ⟨10413,by decide⟩) (atomLeft ⟨10413,by decide⟩) (atomRight ⟨10413,by decide⟩) := by
  have hs : atomSpan ⟨10413,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10413,by decide⟩ = (⟨1150105429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10413,by decide⟩ = (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10413_0_0j0
  · exact n10413_0_0j1
  · exact n10413_0_0j2
  · exact n10413_0_0j3
  · exact n10413_0_0j4
  · exact n10413_0_0j5
  · exact n10413_0_0j6
  · exact n10413_0_0j7
  · exact n10413_0_0j8
  · exact n10413_0_0j9
  · exact n10413_0_0j10
private theorem n10414_0_0j0 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t0
private theorem n10414_0_0j1 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t1
private theorem n10414_0_0j2 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t2
private theorem n10414_0_0j3 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t3
private theorem n10414_0_0j5 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t5
private theorem n10414_0_0j6 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10414_0_0v (fun _ => activeSpan137) n10414_0_0t6
private theorem n10414_0_0j7 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t7
private theorem n10414_0_0j8 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t8
private theorem n10414_0_0j9 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10414_0_0v (by simp) n10414_0_0t9
private theorem n10414_0_0j4 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10414_valid endpointValue10415_valid endpointPass10414_4
private theorem n10414_0_0j10 : SpanFeatureComponent (atomOwner ⟨10414,by decide⟩) 137 (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10414_valid endpointValue10415_valid endpointPass10414_10
theorem atomReplay10414 : Numerics.SpanFeatureBounds (atomOwner ⟨10414,by decide⟩) (atomSpan ⟨10414,by decide⟩) (atomLeft ⟨10414,by decide⟩) (atomRight ⟨10414,by decide⟩) := by
  have hs : atomSpan ⟨10414,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10414,by decide⟩ = (⟨776328239,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10414,by decide⟩ = (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10414_0_0j0
  · exact n10414_0_0j1
  · exact n10414_0_0j2
  · exact n10414_0_0j3
  · exact n10414_0_0j4
  · exact n10414_0_0j5
  · exact n10414_0_0j6
  · exact n10414_0_0j7
  · exact n10414_0_0j8
  · exact n10414_0_0j9
  · exact n10414_0_0j10
private theorem n10415_0_0j0 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t0
private theorem n10415_0_0j1 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t1
private theorem n10415_0_0j2 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t2
private theorem n10415_0_0j3 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t3
private theorem n10415_0_0j5 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t5
private theorem n10415_0_0j6 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10415_0_0v (fun _ => activeSpan137) n10415_0_0t6
private theorem n10415_0_0j7 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t7
private theorem n10415_0_0j8 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t8
private theorem n10415_0_0j9 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10415_0_0v (by simp) n10415_0_0t9
private theorem n10415_0_0j4 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10415_valid endpointValue10416_valid endpointPass10415_4
private theorem n10415_0_0j10 : SpanFeatureComponent (atomOwner ⟨10415,by decide⟩) 137 (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) (⟨17970891,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10415_valid endpointValue10416_valid endpointPass10415_10
theorem atomReplay10415 : Numerics.SpanFeatureBounds (atomOwner ⟨10415,by decide⟩) (atomSpan ⟨10415,by decide⟩) (atomLeft ⟨10415,by decide⟩) (atomRight ⟨10415,by decide⟩) := by
  have hs : atomSpan ⟨10415,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10415,by decide⟩ = (⟨31053413917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10415,by decide⟩ = (⟨17970891,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10415_0_0j0
  · exact n10415_0_0j1
  · exact n10415_0_0j2
  · exact n10415_0_0j3
  · exact n10415_0_0j4
  · exact n10415_0_0j5
  · exact n10415_0_0j6
  · exact n10415_0_0j7
  · exact n10415_0_0j8
  · exact n10415_0_0j9
  · exact n10415_0_0j10
private theorem n10416_0_0j0 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t0
private theorem n10416_0_0j1 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t1
private theorem n10416_0_0j2 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t2
private theorem n10416_0_0j3 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t3
private theorem n10416_0_0j5 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t5
private theorem n10416_0_0j6 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10416_0_0v (fun _ => activeSpan137) n10416_0_0t6
private theorem n10416_0_0j7 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t7
private theorem n10416_0_0j8 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t8
private theorem n10416_0_0j9 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10416_0_0v (by simp) n10416_0_0t9
private theorem n10416_0_0j4 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10416_valid endpointValue10417_valid endpointPass10416_4
private theorem n10416_0_0j10 : SpanFeatureComponent (atomOwner ⟨10416,by decide⟩) 137 (⟨17970891,26214400,by decide,by decide⟩ : ℚ) (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10416_valid endpointValue10417_valid endpointPass10416_10
theorem atomReplay10416 : Numerics.SpanFeatureBounds (atomOwner ⟨10416,by decide⟩) (atomSpan ⟨10416,by decide⟩) (atomLeft ⟨10416,by decide⟩) (atomRight ⟨10416,by decide⟩) := by
  have hs : atomSpan ⟨10416,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10416,by decide⟩ = (⟨17970891,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10416,by decide⟩ = (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10416_0_0j0
  · exact n10416_0_0j1
  · exact n10416_0_0j2
  · exact n10416_0_0j3
  · exact n10416_0_0j4
  · exact n10416_0_0j5
  · exact n10416_0_0j6
  · exact n10416_0_0j7
  · exact n10416_0_0j8
  · exact n10416_0_0j9
  · exact n10416_0_0j10
private theorem n10417_0_0j0 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t0
private theorem n10417_0_0j1 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t1
private theorem n10417_0_0j2 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t2
private theorem n10417_0_0j3 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t3
private theorem n10417_0_0j5 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t5
private theorem n10417_0_0j6 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10417_0_0v (fun _ => activeSpan137) n10417_0_0t6
private theorem n10417_0_0j7 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t7
private theorem n10417_0_0j8 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t8
private theorem n10417_0_0j9 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10417_0_0v (by simp) n10417_0_0t9
private theorem n10417_0_0j4 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10417_valid endpointValue10418_valid endpointPass10417_4
private theorem n10417_0_0j10 : SpanFeatureComponent (atomOwner ⟨10417,by decide⟩) 137 (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10417_valid endpointValue10418_valid endpointPass10417_10
theorem atomReplay10417 : Numerics.SpanFeatureBounds (atomOwner ⟨10417,by decide⟩) (atomSpan ⟨10417,by decide⟩) (atomLeft ⟨10417,by decide⟩) (atomRight ⟨10417,by decide⟩) := by
  have hs : atomSpan ⟨10417,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10417,by decide⟩ = (⟨31053986747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10417,by decide⟩ = (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10417_0_0j0
  · exact n10417_0_0j1
  · exact n10417_0_0j2
  · exact n10417_0_0j3
  · exact n10417_0_0j4
  · exact n10417_0_0j5
  · exact n10417_0_0j6
  · exact n10417_0_0j7
  · exact n10417_0_0j8
  · exact n10417_0_0j9
  · exact n10417_0_0j10
private theorem n10418_0_0j0 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t0
private theorem n10418_0_0j1 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t1
private theorem n10418_0_0j2 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t2
private theorem n10418_0_0j3 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t3
private theorem n10418_0_0j5 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t5
private theorem n10418_0_0j6 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10418_0_0v (fun _ => activeSpan137) n10418_0_0t6
private theorem n10418_0_0j7 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t7
private theorem n10418_0_0j8 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t8
private theorem n10418_0_0j9 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10418_0_0v (by simp) n10418_0_0t9
private theorem n10418_0_0j4 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10418_valid endpointValue10419_valid endpointPass10418_4
private theorem n10418_0_0j10 : SpanFeatureComponent (atomOwner ⟨10418,by decide⟩) 137 (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) (⟨46006763,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10418_valid endpointValue10419_valid endpointPass10418_10
theorem atomReplay10418 : Numerics.SpanFeatureBounds (atomOwner ⟨10418,by decide⟩) (atomSpan ⟨10418,by decide⟩) (atomLeft ⟨10418,by decide⟩) (atomRight ⟨10418,by decide⟩) := by
  have hs : atomSpan ⟨10418,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10418,by decide⟩ = (⟨3881784401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10418,by decide⟩ = (⟨46006763,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10418_0_0j0
  · exact n10418_0_0j1
  · exact n10418_0_0j2
  · exact n10418_0_0j3
  · exact n10418_0_0j4
  · exact n10418_0_0j5
  · exact n10418_0_0j6
  · exact n10418_0_0j7
  · exact n10418_0_0j8
  · exact n10418_0_0j9
  · exact n10418_0_0j10
private theorem n10419_0_0j0 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t0
private theorem n10419_0_0j1 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t1
private theorem n10419_0_0j2 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t2
private theorem n10419_0_0j3 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t3
private theorem n10419_0_0j5 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t5
private theorem n10419_0_0j6 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10419_0_0v (fun _ => activeSpan137) n10419_0_0t6
private theorem n10419_0_0j7 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t7
private theorem n10419_0_0j8 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t8
private theorem n10419_0_0j9 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10419_0_0v (by simp) n10419_0_0t9
private theorem n10419_0_0j4 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10419_valid endpointValue10420_valid endpointPass10419_4
private theorem n10419_0_0j10 : SpanFeatureComponent (atomOwner ⟨10419,by decide⟩) 137 (⟨46006763,67108864,by decide,by decide⟩ : ℚ) (⟨947719,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10419_valid endpointValue10420_valid endpointPass10419_10
theorem atomReplay10419 : Numerics.SpanFeatureBounds (atomOwner ⟨10419,by decide⟩) (atomSpan ⟨10419,by decide⟩) (atomLeft ⟨10419,by decide⟩) (atomRight ⟨10419,by decide⟩) := by
  have hs : atomSpan ⟨10419,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10419,by decide⟩ = (⟨46006763,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10419,by decide⟩ = (⟨947719,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10419_0_0j0
  · exact n10419_0_0j1
  · exact n10419_0_0j2
  · exact n10419_0_0j3
  · exact n10419_0_0j4
  · exact n10419_0_0j5
  · exact n10419_0_0j6
  · exact n10419_0_0j7
  · exact n10419_0_0j8
  · exact n10419_0_0j9
  · exact n10419_0_0j10
private theorem n10420_0_0j0 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t0
private theorem n10420_0_0j1 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t1
private theorem n10420_0_0j2 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t2
private theorem n10420_0_0j3 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t3
private theorem n10420_0_0j5 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t5
private theorem n10420_0_0j6 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10420_0_0v (fun _ => activeSpan137) n10420_0_0t6
private theorem n10420_0_0j7 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t7
private theorem n10420_0_0j8 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t8
private theorem n10420_0_0j9 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10420_0_0v (by simp) n10420_0_0t9
private theorem n10420_0_0j4 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10420_valid endpointValue10421_valid endpointPass10420_4
private theorem n10420_0_0j10 : SpanFeatureComponent (atomOwner ⟨10420,by decide⟩) 137 (⟨947719,1382400,by decide,by decide⟩ : ℚ) (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10420_valid endpointValue10421_valid endpointPass10420_10
theorem atomReplay10420 : Numerics.SpanFeatureBounds (atomOwner ⟨10420,by decide⟩) (atomSpan ⟨10420,by decide⟩) (atomLeft ⟨10420,by decide⟩) (atomRight ⟨10420,by decide⟩) := by
  have hs : atomSpan ⟨10420,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10420,by decide⟩ = (⟨947719,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10420,by decide⟩ = (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10420_0_0j0
  · exact n10420_0_0j1
  · exact n10420_0_0j2
  · exact n10420_0_0j3
  · exact n10420_0_0j4
  · exact n10420_0_0j5
  · exact n10420_0_0j6
  · exact n10420_0_0j7
  · exact n10420_0_0j8
  · exact n10420_0_0j9
  · exact n10420_0_0j10
private theorem n10421_0_0j0 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t0
private theorem n10421_0_0j1 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t1
private theorem n10421_0_0j2 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t2
private theorem n10421_0_0j3 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t3
private theorem n10421_0_0j5 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t5
private theorem n10421_0_0j6 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10421_0_0v (fun _ => activeSpan137) n10421_0_0t6
private theorem n10421_0_0j7 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t7
private theorem n10421_0_0j8 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t8
private theorem n10421_0_0j9 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10421_0_0v (by simp) n10421_0_0t9
private theorem n10421_0_0j4 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10421_valid endpointValue10422_valid endpointPass10421_4
private theorem n10421_0_0j10 : SpanFeatureComponent (atomOwner ⟨10421,by decide⟩) 137 (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) (⟨143775197,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10421_valid endpointValue10422_valid endpointPass10421_10
theorem atomReplay10421 : Numerics.SpanFeatureBounds (atomOwner ⟨10421,by decide⟩) (atomSpan ⟨10421,by decide⟩) (atomLeft ⟨10421,by decide⟩) (atomRight ⟨10421,by decide⟩) := by
  have hs : atomSpan ⟨10421,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10421,by decide⟩ = (⟨31055148703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10421,by decide⟩ = (⟨143775197,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10421_0_0j0
  · exact n10421_0_0j1
  · exact n10421_0_0j2
  · exact n10421_0_0j3
  · exact n10421_0_0j4
  · exact n10421_0_0j5
  · exact n10421_0_0j6
  · exact n10421_0_0j7
  · exact n10421_0_0j8
  · exact n10421_0_0j9
  · exact n10421_0_0j10
private theorem n10422_0_0j0 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t0
private theorem n10422_0_0j1 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t1
private theorem n10422_0_0j2 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t2
private theorem n10422_0_0j3 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t3
private theorem n10422_0_0j5 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t5
private theorem n10422_0_0j6 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10422_0_0v (fun _ => activeSpan137) n10422_0_0t6
private theorem n10422_0_0j7 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t7
private theorem n10422_0_0j8 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t8
private theorem n10422_0_0j9 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10422_0_0v (by simp) n10422_0_0t9
private theorem n10422_0_0j4 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10422_valid endpointValue10423_valid endpointPass10422_4
private theorem n10422_0_0j10 : SpanFeatureComponent (atomOwner ⟨10422,by decide⟩) 137 (⟨143775197,209715200,by decide,by decide⟩ : ℚ) (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10422_valid endpointValue10423_valid endpointPass10422_10
theorem atomReplay10422 : Numerics.SpanFeatureBounds (atomOwner ⟨10422,by decide⟩) (atomSpan ⟨10422,by decide⟩) (atomLeft ⟨10422,by decide⟩) (atomRight ⟨10422,by decide⟩) := by
  have hs : atomSpan ⟨10422,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10422,by decide⟩ = (⟨143775197,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10422,by decide⟩ = (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10422_0_0j0
  · exact n10422_0_0j1
  · exact n10422_0_0j2
  · exact n10422_0_0j3
  · exact n10422_0_0j4
  · exact n10422_0_0j5
  · exact n10422_0_0j6
  · exact n10422_0_0j7
  · exact n10422_0_0j8
  · exact n10422_0_0j9
  · exact n10422_0_0j10
private theorem n10423_0_0j0 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t0
private theorem n10423_0_0j1 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t1
private theorem n10423_0_0j2 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t2
private theorem n10423_0_0j3 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t3
private theorem n10423_0_0j5 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t5
private theorem n10423_0_0j6 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10423_0_0v (fun _ => activeSpan137) n10423_0_0t6
private theorem n10423_0_0j7 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t7
private theorem n10423_0_0j8 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t8
private theorem n10423_0_0j9 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10423_0_0v (by simp) n10423_0_0t9
private theorem n10423_0_0j4 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10423_valid endpointValue10424_valid endpointPass10423_4
private theorem n10423_0_0j10 : SpanFeatureComponent (atomOwner ⟨10423,by decide⟩) 137 (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) (⟨97050107,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10423_valid endpointValue10424_valid endpointPass10423_10
theorem atomReplay10423 : Numerics.SpanFeatureBounds (atomOwner ⟨10423,by decide⟩) (atomSpan ⟨10423,by decide⟩) (atomLeft ⟨10423,by decide⟩) (atomRight ⟨10423,by decide⟩) := by
  have hs : atomSpan ⟨10423,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10423,by decide⟩ = (⟨31055737733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10423,by decide⟩ = (⟨97050107,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10423_0_0j0
  · exact n10423_0_0j1
  · exact n10423_0_0j2
  · exact n10423_0_0j3
  · exact n10423_0_0j4
  · exact n10423_0_0j5
  · exact n10423_0_0j6
  · exact n10423_0_0j7
  · exact n10423_0_0j8
  · exact n10423_0_0j9
  · exact n10423_0_0j10
private theorem n10424_0_0j0 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t0
private theorem n10424_0_0j1 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t1
private theorem n10424_0_0j2 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t2
private theorem n10424_0_0j3 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t3
private theorem n10424_0_0j5 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t5
private theorem n10424_0_0j6 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10424_0_0v (fun _ => activeSpan137) n10424_0_0t6
private theorem n10424_0_0j7 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t7
private theorem n10424_0_0j8 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t8
private theorem n10424_0_0j9 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10424_0_0v (by simp) n10424_0_0t9
private theorem n10424_0_0j4 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10424_valid endpointValue10425_valid endpointPass10424_4
private theorem n10424_0_0j10 : SpanFeatureComponent (atomOwner ⟨10424,by decide⟩) 137 (⟨97050107,141557760,by decide,by decide⟩ : ℚ) (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10424_valid endpointValue10425_valid endpointPass10424_10
theorem atomReplay10424 : Numerics.SpanFeatureBounds (atomOwner ⟨10424,by decide⟩) (atomSpan ⟨10424,by decide⟩) (atomLeft ⟨10424,by decide⟩) (atomRight ⟨10424,by decide⟩) := by
  have hs : atomSpan ⟨10424,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10424,by decide⟩ = (⟨97050107,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10424,by decide⟩ = (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10424_0_0j0
  · exact n10424_0_0j1
  · exact n10424_0_0j2
  · exact n10424_0_0j3
  · exact n10424_0_0j4
  · exact n10424_0_0j5
  · exact n10424_0_0j6
  · exact n10424_0_0j7
  · exact n10424_0_0j8
  · exact n10424_0_0j9
  · exact n10424_0_0j10
private theorem n10425_0_0j0 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t0
private theorem n10425_0_0j1 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t1
private theorem n10425_0_0j2 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t2
private theorem n10425_0_0j3 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t3
private theorem n10425_0_0j5 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t5
private theorem n10425_0_0j6 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10425_0_0v (fun _ => activeSpan137) n10425_0_0t6
private theorem n10425_0_0j7 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t7
private theorem n10425_0_0j8 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t8
private theorem n10425_0_0j9 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10425_0_0v (by simp) n10425_0_0t9
private theorem n10425_0_0j4 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10425_valid endpointValue10426_valid endpointPass10425_4
private theorem n10425_0_0j10 : SpanFeatureComponent (atomOwner ⟨10425,by decide⟩) 137 (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10425_valid endpointValue10426_valid endpointPass10425_10
theorem atomReplay10425 : Numerics.SpanFeatureBounds (atomOwner ⟨10425,by decide⟩) (atomSpan ⟨10425,by decide⟩) (atomLeft ⟨10425,by decide⟩) (atomRight ⟨10425,by decide⟩) := by
  have hs : atomSpan ⟨10425,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10425,by decide⟩ = (⟨1150234521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10425,by decide⟩ = (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10425_0_0j0
  · exact n10425_0_0j1
  · exact n10425_0_0j2
  · exact n10425_0_0j3
  · exact n10425_0_0j4
  · exact n10425_0_0j5
  · exact n10425_0_0j6
  · exact n10425_0_0j7
  · exact n10425_0_0j8
  · exact n10425_0_0j9
  · exact n10425_0_0j10
private theorem n10426_0_0j0 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t0
private theorem n10426_0_0j1 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t1
private theorem n10426_0_0j2 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t2
private theorem n10426_0_0j3 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t3
private theorem n10426_0_0j5 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t5
private theorem n10426_0_0j6 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10426_0_0v (fun _ => activeSpan137) n10426_0_0t6
private theorem n10426_0_0j7 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t7
private theorem n10426_0_0j8 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t8
private theorem n10426_0_0j9 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10426_0_0v (by simp) n10426_0_0t9
private theorem n10426_0_0j4 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10426_valid endpointValue10427_valid endpointPass10426_4
private theorem n10426_0_0j10 : SpanFeatureComponent (atomOwner ⟨10426,by decide⟩) 137 (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10426_valid endpointValue10427_valid endpointPass10426_10
theorem atomReplay10426 : Numerics.SpanFeatureBounds (atomOwner ⟨10426,by decide⟩) (atomSpan ⟨10426,by decide⟩) (atomLeft ⟨10426,by decide⟩) (atomRight ⟨10426,by decide⟩) := by
  have hs : atomSpan ⟨10426,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10426,by decide⟩ = (⟨3882078901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10426,by decide⟩ = (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10426_0_0j0
  · exact n10426_0_0j1
  · exact n10426_0_0j2
  · exact n10426_0_0j3
  · exact n10426_0_0j4
  · exact n10426_0_0j5
  · exact n10426_0_0j6
  · exact n10426_0_0j7
  · exact n10426_0_0j8
  · exact n10426_0_0j9
  · exact n10426_0_0j10
private theorem n10427_0_0j0 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t0
private theorem n10427_0_0j1 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t1
private theorem n10427_0_0j2 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t2
private theorem n10427_0_0j3 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t3
private theorem n10427_0_0j5 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t5
private theorem n10427_0_0j6 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10427_0_0v (fun _ => activeSpan137) n10427_0_0t6
private theorem n10427_0_0j7 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t7
private theorem n10427_0_0j8 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t8
private theorem n10427_0_0j9 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10427_0_0v (by simp) n10427_0_0t9
private theorem n10427_0_0j4 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10427_valid endpointValue10428_valid endpointPass10427_4
private theorem n10427_0_0j10 : SpanFeatureComponent (atomOwner ⟨10427,by decide⟩) 137 (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) (⟨2246617,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10427_valid endpointValue10428_valid endpointPass10427_10
theorem atomReplay10427 : Numerics.SpanFeatureBounds (atomOwner ⟨10427,by decide⟩) (atomSpan ⟨10427,by decide⟩) (atomLeft ⟨10427,by decide⟩) (atomRight ⟨10427,by decide⟩) := by
  have hs : atomSpan ⟨10427,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10427,by decide⟩ = (⟨31056931657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10427,by decide⟩ = (⟨2246617,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10427_0_0j0
  · exact n10427_0_0j1
  · exact n10427_0_0j2
  · exact n10427_0_0j3
  · exact n10427_0_0j4
  · exact n10427_0_0j5
  · exact n10427_0_0j6
  · exact n10427_0_0j7
  · exact n10427_0_0j8
  · exact n10427_0_0j9
  · exact n10427_0_0j10
private theorem n10428_0_0j0 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t0
private theorem n10428_0_0j1 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t1
private theorem n10428_0_0j2 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t2
private theorem n10428_0_0j3 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t3
private theorem n10428_0_0j5 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t5
private theorem n10428_0_0j6 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10428_0_0v (fun _ => activeSpan137) n10428_0_0t6
private theorem n10428_0_0j7 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t7
private theorem n10428_0_0j8 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t8
private theorem n10428_0_0j9 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10428_0_0v (by simp) n10428_0_0t9
private theorem n10428_0_0j4 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10428_valid endpointValue10429_valid endpointPass10428_4
private theorem n10428_0_0j10 : SpanFeatureComponent (atomOwner ⟨10428,by decide⟩) 137 (⟨2246617,3276800,by decide,by decide⟩ : ℚ) (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10428_valid endpointValue10429_valid endpointPass10428_10
theorem atomReplay10428 : Numerics.SpanFeatureBounds (atomOwner ⟨10428,by decide⟩) (atomSpan ⟨10428,by decide⟩) (atomLeft ⟨10428,by decide⟩) (atomRight ⟨10428,by decide⟩) := by
  have hs : atomSpan ⟨10428,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10428,by decide⟩ = (⟨2246617,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10428,by decide⟩ = (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10428_0_0j0
  · exact n10428_0_0j1
  · exact n10428_0_0j2
  · exact n10428_0_0j3
  · exact n10428_0_0j4
  · exact n10428_0_0j5
  · exact n10428_0_0j6
  · exact n10428_0_0j7
  · exact n10428_0_0j8
  · exact n10428_0_0j9
  · exact n10428_0_0j10
private theorem n10429_0_0j0 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t0
private theorem n10429_0_0j1 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t1
private theorem n10429_0_0j2 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t2
private theorem n10429_0_0j3 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t3
private theorem n10429_0_0j5 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t5
private theorem n10429_0_0j6 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10429_0_0v (fun _ => activeSpan137) n10429_0_0t6
private theorem n10429_0_0j7 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t7
private theorem n10429_0_0j8 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t8
private theorem n10429_0_0j9 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10429_0_0v (by simp) n10429_0_0t9
private theorem n10429_0_0j4 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10429_valid endpointValue10430_valid endpointPass10429_4
private theorem n10429_0_0j10 : SpanFeatureComponent (atomOwner ⟨10429,by decide⟩) 137 (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10429_valid endpointValue10430_valid endpointPass10429_10
theorem atomReplay10429 : Numerics.SpanFeatureBounds (atomOwner ⟨10429,by decide⟩) (atomSpan ⟨10429,by decide⟩) (atomLeft ⟨10429,by decide⟩) (atomRight ⟨10429,by decide⟩) := by
  have hs : atomSpan ⟨10429,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10429,by decide⟩ = (⟨6211507291,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10429,by decide⟩ = (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10429_0_0j0
  · exact n10429_0_0j1
  · exact n10429_0_0j2
  · exact n10429_0_0j3
  · exact n10429_0_0j4
  · exact n10429_0_0j5
  · exact n10429_0_0j6
  · exact n10429_0_0j7
  · exact n10429_0_0j8
  · exact n10429_0_0j9
  · exact n10429_0_0j10
private theorem n10430_0_0j0 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t0
private theorem n10430_0_0j1 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t1
private theorem n10430_0_0j2 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t2
private theorem n10430_0_0j3 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t3
private theorem n10430_0_0j5 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t5
private theorem n10430_0_0j6 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10430_0_0v (fun _ => activeSpan137) n10430_0_0t6
private theorem n10430_0_0j7 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t7
private theorem n10430_0_0j8 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t8
private theorem n10430_0_0j9 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10430_0_0v (by simp) n10430_0_0t9
private theorem n10430_0_0j4 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10430_valid endpointValue10431_valid endpointPass10430_4
private theorem n10430_0_0j10 : SpanFeatureComponent (atomOwner ⟨10430,by decide⟩) 137 (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10430_valid endpointValue10431_valid endpointPass10430_10
theorem atomReplay10430 : Numerics.SpanFeatureBounds (atomOwner ⟨10430,by decide⟩) (atomSpan ⟨10430,by decide⟩) (atomLeft ⟨10430,by decide⟩) (atomRight ⟨10430,by decide⟩) := by
  have hs : atomSpan ⟨10430,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10430,by decide⟩ = (⟨3882230099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10430,by decide⟩ = (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10430_0_0j0
  · exact n10430_0_0j1
  · exact n10430_0_0j2
  · exact n10430_0_0j3
  · exact n10430_0_0j4
  · exact n10430_0_0j5
  · exact n10430_0_0j6
  · exact n10430_0_0j7
  · exact n10430_0_0j8
  · exact n10430_0_0j9
  · exact n10430_0_0j10
private theorem n10431_0_0j0 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t0
private theorem n10431_0_0j1 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t1
private theorem n10431_0_0j2 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t2
private theorem n10431_0_0j3 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t3
private theorem n10431_0_0j5 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t5
private theorem n10431_0_0j6 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10431_0_0v (fun _ => activeSpan137) n10431_0_0t6
private theorem n10431_0_0j7 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t7
private theorem n10431_0_0j8 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t8
private theorem n10431_0_0j9 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10431_0_0v (by simp) n10431_0_0t9
private theorem n10431_0_0j4 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10431_valid endpointValue10432_valid endpointPass10431_4
private theorem n10431_0_0j10 : SpanFeatureComponent (atomOwner ⟨10431,by decide⟩) 137 (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) (⟨485288333,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10431_valid endpointValue10432_valid endpointPass10431_10
theorem atomReplay10431 : Numerics.SpanFeatureBounds (atomOwner ⟨10431,by decide⟩) (atomSpan ⟨10431,by decide⟩) (atomLeft ⟨10431,by decide⟩) (atomRight ⟨10431,by decide⟩) := by
  have hs : atomSpan ⟨10431,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10431,by decide⟩ = (⟨1150301719,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10431,by decide⟩ = (⟨485288333,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10431_0_0j0
  · exact n10431_0_0j1
  · exact n10431_0_0j2
  · exact n10431_0_0j3
  · exact n10431_0_0j4
  · exact n10431_0_0j5
  · exact n10431_0_0j6
  · exact n10431_0_0j7
  · exact n10431_0_0j8
  · exact n10431_0_0j9
  · exact n10431_0_0j10

theorem replayPart325 : CoversIndices AtomReplayed 10400 10432 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10400 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10400
  · intro h
    exact atomReplay10401
  · intro h
    exact atomReplay10402
  · intro h
    exact atomReplay10403
  · intro h
    exact atomReplay10404
  · intro h
    exact atomReplay10405
  · intro h
    exact atomReplay10406
  · intro h
    exact atomReplay10407
  · intro h
    exact atomReplay10408
  · intro h
    exact atomReplay10409
  · intro h
    exact atomReplay10410
  · intro h
    exact atomReplay10411
  · intro h
    exact atomReplay10412
  · intro h
    exact atomReplay10413
  · intro h
    exact atomReplay10414
  · intro h
    exact atomReplay10415
  · intro h
    exact atomReplay10416
  · intro h
    exact atomReplay10417
  · intro h
    exact atomReplay10418
  · intro h
    exact atomReplay10419
  · intro h
    exact atomReplay10420
  · intro h
    exact atomReplay10421
  · intro h
    exact atomReplay10422
  · intro h
    exact atomReplay10423
  · intro h
    exact atomReplay10424
  · intro h
    exact atomReplay10425
  · intro h
    exact atomReplay10426
  · intro h
    exact atomReplay10427
  · intro h
    exact atomReplay10428
  · intro h
    exact atomReplay10429
  · intro h
    exact atomReplay10430
  · intro h
    exact atomReplay10431
end Frankl.CertificateFeature
