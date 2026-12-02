import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part073
import Frankl.CertificateFeatureReplay.Part071
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2336_0_0j0 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t0
private theorem n2336_0_0j1 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t1
private theorem n2336_0_0j2 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t2
private theorem n2336_0_0j3 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t3
private theorem n2336_0_0j5 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t5
private theorem n2336_0_0j6 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2336_0_0v (fun _ => activeSpan123) n2336_0_0t6
private theorem n2336_0_0j7 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t7
private theorem n2336_0_0j8 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t8
private theorem n2336_0_0j9 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2336_0_0v (by simp) n2336_0_0t9
private theorem n2336_0_0j4 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2336_valid endpointValue2337_valid endpointPass2336_4
private theorem n2336_0_0j10 : SpanFeatureComponent (atomOwner ⟨2336,by decide⟩) 123 (⟨437886881,707788800,by decide,by decide⟩ : ℚ) (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2336_valid endpointValue2337_valid endpointPass2336_10
theorem atomReplay2336 : Numerics.SpanFeatureBounds (atomOwner ⟨2336,by decide⟩) (atomSpan ⟨2336,by decide⟩) (atomLeft ⟨2336,by decide⟩) (atomRight ⟨2336,by decide⟩) := by
  have hs : atomSpan ⟨2336,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2336,by decide⟩ = (⟨437886881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2336,by decide⟩ = (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2336_0_0j0
  · exact n2336_0_0j1
  · exact n2336_0_0j2
  · exact n2336_0_0j3
  · exact n2336_0_0j4
  · exact n2336_0_0j5
  · exact n2336_0_0j6
  · exact n2336_0_0j7
  · exact n2336_0_0j8
  · exact n2336_0_0j9
  · exact n2336_0_0j10
private theorem n2337_0_0j0 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t0
private theorem n2337_0_0j1 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t1
private theorem n2337_0_0j2 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t2
private theorem n2337_0_0j3 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t3
private theorem n2337_0_0j5 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t5
private theorem n2337_0_0j6 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2337_0_0v (fun _ => activeSpan123) n2337_0_0t6
private theorem n2337_0_0j7 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t7
private theorem n2337_0_0j8 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t8
private theorem n2337_0_0j9 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2337_0_0v (by simp) n2337_0_0t9
private theorem n2337_0_0j4 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2337_valid endpointValue2338_valid endpointPass2337_4
private theorem n2337_0_0j10 : SpanFeatureComponent (atomOwner ⟨2337,by decide⟩) 123 (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) (⟨129747923,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2337_valid endpointValue2338_valid endpointPass2337_10
theorem atomReplay2337 : Numerics.SpanFeatureBounds (atomOwner ⟨2337,by decide⟩) (atomSpan ⟨2337,by decide⟩) (atomLeft ⟨2337,by decide⟩) (atomRight ⟨2337,by decide⟩) := by
  have hs : atomSpan ⟨2337,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2337,by decide⟩ = (⟨28025156251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2337,by decide⟩ = (⟨129747923,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2337_0_0j0
  · exact n2337_0_0j1
  · exact n2337_0_0j2
  · exact n2337_0_0j3
  · exact n2337_0_0j4
  · exact n2337_0_0j5
  · exact n2337_0_0j6
  · exact n2337_0_0j7
  · exact n2337_0_0j8
  · exact n2337_0_0j9
  · exact n2337_0_0j10
private theorem n2338_0_0j0 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t0
private theorem n2338_0_0j1 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t1
private theorem n2338_0_0j2 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t2
private theorem n2338_0_0j3 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t3
private theorem n2338_0_0j5 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t5
private theorem n2338_0_0j6 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2338_0_0v (fun _ => activeSpan123) n2338_0_0t6
private theorem n2338_0_0j7 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t7
private theorem n2338_0_0j8 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t8
private theorem n2338_0_0j9 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2338_0_0v (by simp) n2338_0_0t9
private theorem n2338_0_0j4 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2338_valid endpointValue2339_valid endpointPass2338_4
private theorem n2338_0_0j10 : SpanFeatureComponent (atomOwner ⟨2338,by decide⟩) 123 (⟨129747923,209715200,by decide,by decide⟩ : ℚ) (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2338_valid endpointValue2339_valid endpointPass2338_10
theorem atomReplay2338 : Numerics.SpanFeatureBounds (atomOwner ⟨2338,by decide⟩) (atomSpan ⟨2338,by decide⟩) (atomLeft ⟨2338,by decide⟩) (atomRight ⟨2338,by decide⟩) := by
  have hs : atomSpan ⟨2338,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2338,by decide⟩ = (⟨129747923,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2338,by decide⟩ = (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2338_0_0j0
  · exact n2338_0_0j1
  · exact n2338_0_0j2
  · exact n2338_0_0j3
  · exact n2338_0_0j4
  · exact n2338_0_0j5
  · exact n2338_0_0j6
  · exact n2338_0_0j7
  · exact n2338_0_0j8
  · exact n2338_0_0j9
  · exact n2338_0_0j10
private theorem n2339_0_0j0 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t0
private theorem n2339_0_0j1 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t1
private theorem n2339_0_0j2 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t2
private theorem n2339_0_0j3 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t3
private theorem n2339_0_0j5 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t5
private theorem n2339_0_0j6 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2339_0_0v (fun _ => activeSpan123) n2339_0_0t6
private theorem n2339_0_0j7 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t7
private theorem n2339_0_0j8 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t8
private theorem n2339_0_0j9 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2339_0_0v (by simp) n2339_0_0t9
private theorem n2339_0_0j4 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2339_valid endpointValue2340_valid endpointPass2339_4
private theorem n2339_0_0j10 : SpanFeatureComponent (atomOwner ⟨2339,by decide⟩) 123 (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) (⟨3341,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2339_valid endpointValue2340_valid endpointPass2339_10
theorem atomReplay2339 : Numerics.SpanFeatureBounds (atomOwner ⟨2339,by decide⟩) (atomSpan ⟨2339,by decide⟩) (atomLeft ⟨2339,by decide⟩) (atomRight ⟨2339,by decide⟩) := by
  have hs : atomSpan ⟨2339,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2339,by decide⟩ = (⟨28025945729,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2339,by decide⟩ = (⟨3341,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2339_0_0j0
  · exact n2339_0_0j1
  · exact n2339_0_0j2
  · exact n2339_0_0j3
  · exact n2339_0_0j4
  · exact n2339_0_0j5
  · exact n2339_0_0j6
  · exact n2339_0_0j7
  · exact n2339_0_0j8
  · exact n2339_0_0j9
  · exact n2339_0_0j10
private theorem n2340_0_0j0 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t0
private theorem n2340_0_0j1 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t1
private theorem n2340_0_0j2 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t2
private theorem n2340_0_0j3 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t3
private theorem n2340_0_0j5 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t5
private theorem n2340_0_0j6 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2340_0_0v (fun _ => activeSpan123) n2340_0_0t6
private theorem n2340_0_0j7 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t7
private theorem n2340_0_0j8 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t8
private theorem n2340_0_0j9 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2340_0_0v (by simp) n2340_0_0t9
private theorem n2340_0_0j4 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2340_valid endpointValue2341_valid endpointPass2340_4
private theorem n2340_0_0j10 : SpanFeatureComponent (atomOwner ⟨2340,by decide⟩) 123 (⟨3341,5400,by decide,by decide⟩ : ℚ) (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2340_valid endpointValue2341_valid endpointPass2340_10
theorem atomReplay2340 : Numerics.SpanFeatureBounds (atomOwner ⟨2340,by decide⟩) (atomSpan ⟨2340,by decide⟩) (atomLeft ⟨2340,by decide⟩) (atomRight ⟨2340,by decide⟩) := by
  have hs : atomSpan ⟨2340,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2340,by decide⟩ = (⟨3341,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2340,by decide⟩ = (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2340_0_0j0
  · exact n2340_0_0j1
  · exact n2340_0_0j2
  · exact n2340_0_0j3
  · exact n2340_0_0j4
  · exact n2340_0_0j5
  · exact n2340_0_0j6
  · exact n2340_0_0j7
  · exact n2340_0_0j8
  · exact n2340_0_0j9
  · exact n2340_0_0j10
private theorem n2341_0_0j0 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t0
private theorem n2341_0_0j1 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t1
private theorem n2341_0_0j2 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t2
private theorem n2341_0_0j3 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t3
private theorem n2341_0_0j5 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t5
private theorem n2341_0_0j6 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2341_0_0v (fun _ => activeSpan123) n2341_0_0t6
private theorem n2341_0_0j7 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t7
private theorem n2341_0_0j8 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t8
private theorem n2341_0_0j9 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2341_0_0v (by simp) n2341_0_0t9
private theorem n2341_0_0j4 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2341_valid endpointValue2342_valid endpointPass2341_4
private theorem n2341_0_0j10 : SpanFeatureComponent (atomOwner ⟨2341,by decide⟩) 123 (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2341_valid endpointValue2342_valid endpointPass2341_10
theorem atomReplay2341 : Numerics.SpanFeatureBounds (atomOwner ⟨2341,by decide⟩) (atomSpan ⟨2341,by decide⟩) (atomLeft ⟨2341,by decide⟩) (atomRight ⟨2341,by decide⟩) := by
  have hs : atomSpan ⟨2341,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2341,by decide⟩ = (⟨1038027117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2341,by decide⟩ = (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2341_0_0j0
  · exact n2341_0_0j1
  · exact n2341_0_0j2
  · exact n2341_0_0j3
  · exact n2341_0_0j4
  · exact n2341_0_0j5
  · exact n2341_0_0j6
  · exact n2341_0_0j7
  · exact n2341_0_0j8
  · exact n2341_0_0j9
  · exact n2341_0_0j10
private theorem n2342_0_0j0 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t0
private theorem n2342_0_0j1 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t1
private theorem n2342_0_0j2 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t2
private theorem n2342_0_0j3 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t3
private theorem n2342_0_0j5 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t5
private theorem n2342_0_0j6 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2342_0_0v (fun _ => activeSpan123) n2342_0_0t6
private theorem n2342_0_0j7 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t7
private theorem n2342_0_0j8 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t8
private theorem n2342_0_0j9 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2342_0_0v (by simp) n2342_0_0t9
private theorem n2342_0_0j4 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2342_valid endpointValue2343_valid endpointPass2342_4
private theorem n2342_0_0j10 : SpanFeatureComponent (atomOwner ⟨2342,by decide⟩) 123 (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2342_valid endpointValue2343_valid endpointPass2342_10
theorem atomReplay2342 : Numerics.SpanFeatureBounds (atomOwner ⟨2342,by decide⟩) (atomSpan ⟨2342,by decide⟩) (atomLeft ⟨2342,by decide⟩) (atomRight ⟨2342,by decide⟩) := by
  have hs : atomSpan ⟨2342,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2342,by decide⟩ = (⟨3503390527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2342,by decide⟩ = (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2342_0_0j0
  · exact n2342_0_0j1
  · exact n2342_0_0j2
  · exact n2342_0_0j3
  · exact n2342_0_0j4
  · exact n2342_0_0j5
  · exact n2342_0_0j6
  · exact n2342_0_0j7
  · exact n2342_0_0j8
  · exact n2342_0_0j9
  · exact n2342_0_0j10
private theorem n2343_0_0j0 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t0
private theorem n2343_0_0j1 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t1
private theorem n2343_0_0j2 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t2
private theorem n2343_0_0j3 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t3
private theorem n2343_0_0j5 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t5
private theorem n2343_0_0j6 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2343_0_0v (fun _ => activeSpan123) n2343_0_0t6
private theorem n2343_0_0j7 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t7
private theorem n2343_0_0j8 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t8
private theorem n2343_0_0j9 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2343_0_0v (by simp) n2343_0_0t9
private theorem n2343_0_0j4 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2343_valid endpointValue2344_valid endpointPass2343_4
private theorem n2343_0_0j10 : SpanFeatureComponent (atomOwner ⟨2343,by decide⟩) 123 (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) (⟨16219853,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2343_valid endpointValue2344_valid endpointPass2343_10
theorem atomReplay2343 : Numerics.SpanFeatureBounds (atomOwner ⟨2343,by decide⟩) (atomSpan ⟨2343,by decide⟩) (atomLeft ⟨2343,by decide⟩) (atomRight ⟨2343,by decide⟩) := by
  have hs : atomSpan ⟨2343,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2343,by decide⟩ = (⟨28027515493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2343,by decide⟩ = (⟨16219853,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2343_0_0j0
  · exact n2343_0_0j1
  · exact n2343_0_0j2
  · exact n2343_0_0j3
  · exact n2343_0_0j4
  · exact n2343_0_0j5
  · exact n2343_0_0j6
  · exact n2343_0_0j7
  · exact n2343_0_0j8
  · exact n2343_0_0j9
  · exact n2343_0_0j10
private theorem n2344_0_0j0 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t0
private theorem n2344_0_0j1 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t1
private theorem n2344_0_0j2 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t2
private theorem n2344_0_0j3 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t3
private theorem n2344_0_0j5 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t5
private theorem n2344_0_0j6 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2344_0_0v (fun _ => activeSpan123) n2344_0_0t6
private theorem n2344_0_0j7 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t7
private theorem n2344_0_0j8 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t8
private theorem n2344_0_0j9 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2344_0_0v (by simp) n2344_0_0t9
private theorem n2344_0_0j4 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2344_valid endpointValue2345_valid endpointPass2344_4
private theorem n2344_0_0j10 : SpanFeatureComponent (atomOwner ⟨2344,by decide⟩) 123 (⟨16219853,26214400,by decide,by decide⟩ : ℚ) (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2344_valid endpointValue2345_valid endpointPass2344_10
theorem atomReplay2344 : Numerics.SpanFeatureBounds (atomOwner ⟨2344,by decide⟩) (atomSpan ⟨2344,by decide⟩) (atomLeft ⟨2344,by decide⟩) (atomRight ⟨2344,by decide⟩) := by
  have hs : atomSpan ⟨2344,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2344,by decide⟩ = (⟨16219853,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2344,by decide⟩ = (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2344_0_0j0
  · exact n2344_0_0j1
  · exact n2344_0_0j2
  · exact n2344_0_0j3
  · exact n2344_0_0j4
  · exact n2344_0_0j5
  · exact n2344_0_0j6
  · exact n2344_0_0j7
  · exact n2344_0_0j8
  · exact n2344_0_0j9
  · exact n2344_0_0j10
private theorem n2345_0_0j0 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t0
private theorem n2345_0_0j1 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t1
private theorem n2345_0_0j2 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t2
private theorem n2345_0_0j3 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t3
private theorem n2345_0_0j5 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t5
private theorem n2345_0_0j6 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2345_0_0v (fun _ => activeSpan123) n2345_0_0t6
private theorem n2345_0_0j7 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t7
private theorem n2345_0_0j8 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t8
private theorem n2345_0_0j9 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2345_0_0v (by simp) n2345_0_0t9
private theorem n2345_0_0j4 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2345_valid endpointValue2346_valid endpointPass2345_4
private theorem n2345_0_0j10 : SpanFeatureComponent (atomOwner ⟨2345,by decide⟩) 123 (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2345_valid endpointValue2346_valid endpointPass2345_10
theorem atomReplay2345 : Numerics.SpanFeatureBounds (atomOwner ⟨2345,by decide⟩) (atomSpan ⟨2345,by decide⟩) (atomLeft ⟨2345,by decide⟩) (atomRight ⟨2345,by decide⟩) := by
  have hs : atomSpan ⟨2345,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2345,by decide⟩ = (⟨28028295683,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2345,by decide⟩ = (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2345_0_0j0
  · exact n2345_0_0j1
  · exact n2345_0_0j2
  · exact n2345_0_0j3
  · exact n2345_0_0j4
  · exact n2345_0_0j5
  · exact n2345_0_0j6
  · exact n2345_0_0j7
  · exact n2345_0_0j8
  · exact n2345_0_0j9
  · exact n2345_0_0j10
private theorem n2346_0_0j0 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t0
private theorem n2346_0_0j1 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t1
private theorem n2346_0_0j2 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t2
private theorem n2346_0_0j3 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t3
private theorem n2346_0_0j5 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t5
private theorem n2346_0_0j6 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2346_0_0v (fun _ => activeSpan123) n2346_0_0t6
private theorem n2346_0_0j7 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t7
private theorem n2346_0_0j8 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t8
private theorem n2346_0_0j9 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2346_0_0v (by simp) n2346_0_0t9
private theorem n2346_0_0j4 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2346_valid endpointValue2347_valid endpointPass2346_4
private theorem n2346_0_0j10 : SpanFeatureComponent (atomOwner ⟨2346,by decide⟩) 123 (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2346_valid endpointValue2347_valid endpointPass2346_10
theorem atomReplay2346 : Numerics.SpanFeatureBounds (atomOwner ⟨2346,by decide⟩) (atomSpan ⟨2346,by decide⟩) (atomLeft ⟨2346,by decide⟩) (atomRight ⟨2346,by decide⟩) := by
  have hs : atomSpan ⟨2346,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2346,by decide⟩ = (⟨3503585573,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2346,by decide⟩ = (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2346_0_0j0
  · exact n2346_0_0j1
  · exact n2346_0_0j2
  · exact n2346_0_0j3
  · exact n2346_0_0j4
  · exact n2346_0_0j5
  · exact n2346_0_0j6
  · exact n2346_0_0j7
  · exact n2346_0_0j8
  · exact n2346_0_0j9
  · exact n2346_0_0j10
private theorem n2347_0_0j0 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t0
private theorem n2347_0_0j1 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t1
private theorem n2347_0_0j2 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t2
private theorem n2347_0_0j3 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t3
private theorem n2347_0_0j5 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t5
private theorem n2347_0_0j6 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2347_0_0v (fun _ => activeSpan123) n2347_0_0t6
private theorem n2347_0_0j7 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t7
private theorem n2347_0_0j8 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t8
private theorem n2347_0_0j9 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2347_0_0v (by simp) n2347_0_0t9
private theorem n2347_0_0j4 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2347_valid endpointValue2348_valid endpointPass2347_4
private theorem n2347_0_0j10 : SpanFeatureComponent (atomOwner ⟨2347,by decide⟩) 123 (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) (⟨54745039,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2347_valid endpointValue2348_valid endpointPass2347_10
theorem atomReplay2347 : Numerics.SpanFeatureBounds (atomOwner ⟨2347,by decide⟩) (atomSpan ⟨2347,by decide⟩) (atomLeft ⟨2347,by decide⟩) (atomRight ⟨2347,by decide⟩) := by
  have hs : atomSpan ⟨2347,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2347,by decide⟩ = (⟨1038113803,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2347,by decide⟩ = (⟨54745039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2347_0_0j0
  · exact n2347_0_0j1
  · exact n2347_0_0j2
  · exact n2347_0_0j3
  · exact n2347_0_0j4
  · exact n2347_0_0j5
  · exact n2347_0_0j6
  · exact n2347_0_0j7
  · exact n2347_0_0j8
  · exact n2347_0_0j9
  · exact n2347_0_0j10
private theorem n2348_0_0j0 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t0
private theorem n2348_0_0j1 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t1
private theorem n2348_0_0j2 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t2
private theorem n2348_0_0j3 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t3
private theorem n2348_0_0j5 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t5
private theorem n2348_0_0j6 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2348_0_0v (fun _ => activeSpan123) n2348_0_0t6
private theorem n2348_0_0j7 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t7
private theorem n2348_0_0j8 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t8
private theorem n2348_0_0j9 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2348_0_0v (by simp) n2348_0_0t9
private theorem n2348_0_0j4 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2348_valid endpointValue2349_valid endpointPass2348_4
private theorem n2348_0_0j10 : SpanFeatureComponent (atomOwner ⟨2348,by decide⟩) 123 (⟨54745039,88473600,by decide,by decide⟩ : ℚ) (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2348_valid endpointValue2349_valid endpointPass2348_10
theorem atomReplay2348 : Numerics.SpanFeatureBounds (atomOwner ⟨2348,by decide⟩) (atomSpan ⟨2348,by decide⟩) (atomLeft ⟨2348,by decide⟩) (atomRight ⟨2348,by decide⟩) := by
  have hs : atomSpan ⟨2348,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2348,by decide⟩ = (⟨54745039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2348,by decide⟩ = (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2348_0_0j0
  · exact n2348_0_0j1
  · exact n2348_0_0j2
  · exact n2348_0_0j3
  · exact n2348_0_0j4
  · exact n2348_0_0j5
  · exact n2348_0_0j6
  · exact n2348_0_0j7
  · exact n2348_0_0j8
  · exact n2348_0_0j9
  · exact n2348_0_0j10
private theorem n2349_0_0j0 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t0
private theorem n2349_0_0j1 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t1
private theorem n2349_0_0j2 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t2
private theorem n2349_0_0j3 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t3
private theorem n2349_0_0j5 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t5
private theorem n2349_0_0j6 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2349_0_0v (fun _ => activeSpan123) n2349_0_0t6
private theorem n2349_0_0j7 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t7
private theorem n2349_0_0j8 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t8
private theorem n2349_0_0j9 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2349_0_0v (by simp) n2349_0_0t9
private theorem n2349_0_0j4 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2349_valid endpointValue2350_valid endpointPass2349_4
private theorem n2349_0_0j10 : SpanFeatureComponent (atomOwner ⟨2349,by decide⟩) 123 (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) (⟨129769593,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2349_valid endpointValue2350_valid endpointPass2349_10
theorem atomReplay2349 : Numerics.SpanFeatureBounds (atomOwner ⟨2349,by decide⟩) (atomSpan ⟨2349,by decide⟩) (atomLeft ⟨2349,by decide⟩) (atomRight ⟨2349,by decide⟩) := by
  have hs : atomSpan ⟨2349,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2349,by decide⟩ = (⟨28029846439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2349,by decide⟩ = (⟨129769593,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2349_0_0j0
  · exact n2349_0_0j1
  · exact n2349_0_0j2
  · exact n2349_0_0j3
  · exact n2349_0_0j4
  · exact n2349_0_0j5
  · exact n2349_0_0j6
  · exact n2349_0_0j7
  · exact n2349_0_0j8
  · exact n2349_0_0j9
  · exact n2349_0_0j10
private theorem n2350_0_0j0 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t0
private theorem n2350_0_0j1 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t1
private theorem n2350_0_0j2 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t2
private theorem n2350_0_0j3 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t3
private theorem n2350_0_0j5 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t5
private theorem n2350_0_0j6 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2350_0_0v (fun _ => activeSpan123) n2350_0_0t6
private theorem n2350_0_0j7 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t7
private theorem n2350_0_0j8 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t8
private theorem n2350_0_0j9 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2350_0_0v (by simp) n2350_0_0t9
private theorem n2350_0_0j4 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2350_valid endpointValue2351_valid endpointPass2350_4
private theorem n2350_0_0j10 : SpanFeatureComponent (atomOwner ⟨2350,by decide⟩) 123 (⟨129769593,209715200,by decide,by decide⟩ : ℚ) (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2350_valid endpointValue2351_valid endpointPass2350_10
theorem atomReplay2350 : Numerics.SpanFeatureBounds (atomOwner ⟨2350,by decide⟩) (atomSpan ⟨2350,by decide⟩) (atomLeft ⟨2350,by decide⟩) (atomRight ⟨2350,by decide⟩) := by
  have hs : atomSpan ⟨2350,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2350,by decide⟩ = (⟨129769593,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2350,by decide⟩ = (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2350_0_0j0
  · exact n2350_0_0j1
  · exact n2350_0_0j2
  · exact n2350_0_0j3
  · exact n2350_0_0j4
  · exact n2350_0_0j5
  · exact n2350_0_0j6
  · exact n2350_0_0j7
  · exact n2350_0_0j8
  · exact n2350_0_0j9
  · exact n2350_0_0j10
private theorem n2351_0_0j0 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t0
private theorem n2351_0_0j1 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t1
private theorem n2351_0_0j2 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t2
private theorem n2351_0_0j3 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t3
private theorem n2351_0_0j5 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t5
private theorem n2351_0_0j6 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2351_0_0v (fun _ => activeSpan123) n2351_0_0t6
private theorem n2351_0_0j7 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t7
private theorem n2351_0_0j8 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t8
private theorem n2351_0_0j9 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2351_0_0v (by simp) n2351_0_0t9
private theorem n2351_0_0j4 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2351_valid endpointValue2352_valid endpointPass2351_4
private theorem n2351_0_0j10 : SpanFeatureComponent (atomOwner ⟨2351,by decide⟩) 123 (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) (⟨437984389,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2351_valid endpointValue2352_valid endpointPass2351_10
theorem atomReplay2351 : Numerics.SpanFeatureBounds (atomOwner ⟨2351,by decide⟩) (atomSpan ⟨2351,by decide⟩) (atomLeft ⟨2351,by decide⟩) (atomRight ⟨2351,by decide⟩) := by
  have hs : atomSpan ⟨2351,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2351,by decide⟩ = (⟨28030616909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2351,by decide⟩ = (⟨437984389,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2351_0_0j0
  · exact n2351_0_0j1
  · exact n2351_0_0j2
  · exact n2351_0_0j3
  · exact n2351_0_0j4
  · exact n2351_0_0j5
  · exact n2351_0_0j6
  · exact n2351_0_0j7
  · exact n2351_0_0j8
  · exact n2351_0_0j9
  · exact n2351_0_0j10
private theorem n2352_0_0j0 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t0
private theorem n2352_0_0j1 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t1
private theorem n2352_0_0j2 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t2
private theorem n2352_0_0j3 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t3
private theorem n2352_0_0j5 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t5
private theorem n2352_0_0j6 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2352_0_0v (fun _ => activeSpan123) n2352_0_0t6
private theorem n2352_0_0j7 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t7
private theorem n2352_0_0j8 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t8
private theorem n2352_0_0j9 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2352_0_0v (by simp) n2352_0_0t9
private theorem n2352_0_0j4 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2352_valid endpointValue2353_valid endpointPass2352_4
private theorem n2352_0_0j10 : SpanFeatureComponent (atomOwner ⟨2352,by decide⟩) 123 (⟨437984389,707788800,by decide,by decide⟩ : ℚ) (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2352_valid endpointValue2353_valid endpointPass2352_10
theorem atomReplay2352 : Numerics.SpanFeatureBounds (atomOwner ⟨2352,by decide⟩) (atomSpan ⟨2352,by decide⟩) (atomLeft ⟨2352,by decide⟩) (atomRight ⟨2352,by decide⟩) := by
  have hs : atomSpan ⟨2352,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2352,by decide⟩ = (⟨437984389,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2352,by decide⟩ = (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2352_0_0j0
  · exact n2352_0_0j1
  · exact n2352_0_0j2
  · exact n2352_0_0j3
  · exact n2352_0_0j4
  · exact n2352_0_0j5
  · exact n2352_0_0j6
  · exact n2352_0_0j7
  · exact n2352_0_0j8
  · exact n2352_0_0j9
  · exact n2352_0_0j10
private theorem n2353_0_0j0 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t0
private theorem n2353_0_0j1 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t1
private theorem n2353_0_0j2 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t2
private theorem n2353_0_0j3 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t3
private theorem n2353_0_0j5 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t5
private theorem n2353_0_0j6 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2353_0_0v (fun _ => activeSpan123) n2353_0_0t6
private theorem n2353_0_0j7 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t7
private theorem n2353_0_0j8 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t8
private theorem n2353_0_0j9 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2353_0_0v (by simp) n2353_0_0t9
private theorem n2353_0_0j4 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2353_valid endpointValue2354_valid endpointPass2353_4
private theorem n2353_0_0j10 : SpanFeatureComponent (atomOwner ⟨2353,by decide⟩) 123 (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2353_valid endpointValue2354_valid endpointPass2353_10
theorem atomReplay2353 : Numerics.SpanFeatureBounds (atomOwner ⟨2353,by decide⟩) (atomSpan ⟨2353,by decide⟩) (atomLeft ⟨2353,by decide⟩) (atomRight ⟨2353,by decide⟩) := by
  have hs : atomSpan ⟨2353,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2353,by decide⟩ = (⟨1038199409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2353,by decide⟩ = (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2353_0_0j0
  · exact n2353_0_0j1
  · exact n2353_0_0j2
  · exact n2353_0_0j3
  · exact n2353_0_0j4
  · exact n2353_0_0j5
  · exact n2353_0_0j6
  · exact n2353_0_0j7
  · exact n2353_0_0j8
  · exact n2353_0_0j9
  · exact n2353_0_0j10
private theorem n2354_0_0j0 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t0
private theorem n2354_0_0j1 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t1
private theorem n2354_0_0j2 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t2
private theorem n2354_0_0j3 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t3
private theorem n2354_0_0j5 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t5
private theorem n2354_0_0j6 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2354_0_0v (fun _ => activeSpan123) n2354_0_0t6
private theorem n2354_0_0j7 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t7
private theorem n2354_0_0j8 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t8
private theorem n2354_0_0j9 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2354_0_0v (by simp) n2354_0_0t9
private theorem n2354_0_0j4 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2354_valid endpointValue2355_valid endpointPass2354_4
private theorem n2354_0_0j10 : SpanFeatureComponent (atomOwner ⟨2354,by decide⟩) 123 (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2354_valid endpointValue2355_valid endpointPass2354_10
theorem atomReplay2354 : Numerics.SpanFeatureBounds (atomOwner ⟨2354,by decide⟩) (atomSpan ⟨2354,by decide⟩) (atomLeft ⟨2354,by decide⟩) (atomRight ⟨2354,by decide⟩) := by
  have hs : atomSpan ⟨2354,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2354,by decide⟩ = (⟨3503970793,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2354,by decide⟩ = (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2354_0_0j0
  · exact n2354_0_0j1
  · exact n2354_0_0j2
  · exact n2354_0_0j3
  · exact n2354_0_0j4
  · exact n2354_0_0j5
  · exact n2354_0_0j6
  · exact n2354_0_0j7
  · exact n2354_0_0j8
  · exact n2354_0_0j9
  · exact n2354_0_0j10
private theorem n2355_0_0j0 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t0
private theorem n2355_0_0j1 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t1
private theorem n2355_0_0j2 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t2
private theorem n2355_0_0j3 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t3
private theorem n2355_0_0j5 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t5
private theorem n2355_0_0j6 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2355_0_0v (fun _ => activeSpan123) n2355_0_0t6
private theorem n2355_0_0j7 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t7
private theorem n2355_0_0j8 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t8
private theorem n2355_0_0j9 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2355_0_0v (by simp) n2355_0_0t9
private theorem n2355_0_0j4 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2355_valid endpointValue2356_valid endpointPass2355_4
private theorem n2355_0_0j10 : SpanFeatureComponent (atomOwner ⟨2355,by decide⟩) 123 (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) (⟨253477,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2355_valid endpointValue2356_valid endpointPass2355_10
theorem atomReplay2355 : Numerics.SpanFeatureBounds (atomOwner ⟨2355,by decide⟩) (atomSpan ⟨2355,by decide⟩) (atomLeft ⟨2355,by decide⟩) (atomRight ⟨2355,by decide⟩) := by
  have hs : atomSpan ⟨2355,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2355,by decide⟩ = (⟨28032147793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2355,by decide⟩ = (⟨253477,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2355_0_0j0
  · exact n2355_0_0j1
  · exact n2355_0_0j2
  · exact n2355_0_0j3
  · exact n2355_0_0j4
  · exact n2355_0_0j5
  · exact n2355_0_0j6
  · exact n2355_0_0j7
  · exact n2355_0_0j8
  · exact n2355_0_0j9
  · exact n2355_0_0j10
private theorem n2356_0_0j0 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t0
private theorem n2356_0_0j1 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t1
private theorem n2356_0_0j2 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t2
private theorem n2356_0_0j3 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t3
private theorem n2356_0_0j5 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t5
private theorem n2356_0_0j6 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2356_0_0v (fun _ => activeSpan123) n2356_0_0t6
private theorem n2356_0_0j7 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t7
private theorem n2356_0_0j8 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t8
private theorem n2356_0_0j9 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2356_0_0v (by simp) n2356_0_0t9
private theorem n2356_0_0j4 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2356_valid endpointValue2357_valid endpointPass2356_4
private theorem n2356_0_0j10 : SpanFeatureComponent (atomOwner ⟨2356,by decide⟩) 123 (⟨253477,409600,by decide,by decide⟩ : ℚ) (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2356_valid endpointValue2357_valid endpointPass2356_10
theorem atomReplay2356 : Numerics.SpanFeatureBounds (atomOwner ⟨2356,by decide⟩) (atomSpan ⟨2356,by decide⟩) (atomLeft ⟨2356,by decide⟩) (atomRight ⟨2356,by decide⟩) := by
  have hs : atomSpan ⟨2356,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2356,by decide⟩ = (⟨253477,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2356,by decide⟩ = (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2356_0_0j0
  · exact n2356_0_0j1
  · exact n2356_0_0j2
  · exact n2356_0_0j3
  · exact n2356_0_0j4
  · exact n2356_0_0j5
  · exact n2356_0_0j6
  · exact n2356_0_0j7
  · exact n2356_0_0j8
  · exact n2356_0_0j9
  · exact n2356_0_0j10
private theorem n2357_0_0j0 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t0
private theorem n2357_0_0j1 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t1
private theorem n2357_0_0j2 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t2
private theorem n2357_0_0j3 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t3
private theorem n2357_0_0j5 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t5
private theorem n2357_0_0j6 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2357_0_0v (fun _ => activeSpan123) n2357_0_0t6
private theorem n2357_0_0j7 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t7
private theorem n2357_0_0j8 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t8
private theorem n2357_0_0j9 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2357_0_0v (by simp) n2357_0_0t9
private theorem n2357_0_0j4 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2357_valid endpointValue2358_valid endpointPass2357_4
private theorem n2357_0_0j10 : SpanFeatureComponent (atomOwner ⟨2357,by decide⟩) 123 (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2357_valid endpointValue2358_valid endpointPass2357_10
theorem atomReplay2357 : Numerics.SpanFeatureBounds (atomOwner ⟨2357,by decide⟩) (atomSpan ⟨2357,by decide⟩) (atomLeft ⟨2357,by decide⟩) (atomRight ⟨2357,by decide⟩) := by
  have hs : atomSpan ⟨2357,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2357,by decide⟩ = (⟨28032908111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2357,by decide⟩ = (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2357_0_0j0
  · exact n2357_0_0j1
  · exact n2357_0_0j2
  · exact n2357_0_0j3
  · exact n2357_0_0j4
  · exact n2357_0_0j5
  · exact n2357_0_0j6
  · exact n2357_0_0j7
  · exact n2357_0_0j8
  · exact n2357_0_0j9
  · exact n2357_0_0j10
private theorem n2358_0_0j0 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t0
private theorem n2358_0_0j1 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t1
private theorem n2358_0_0j2 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t2
private theorem n2358_0_0j3 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t3
private theorem n2358_0_0j5 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t5
private theorem n2358_0_0j6 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2358_0_0v (fun _ => activeSpan123) n2358_0_0t6
private theorem n2358_0_0j7 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t7
private theorem n2358_0_0j8 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t8
private theorem n2358_0_0j9 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2358_0_0v (by simp) n2358_0_0t9
private theorem n2358_0_0j4 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2358_valid endpointValue2359_valid endpointPass2358_4
private theorem n2358_0_0j10 : SpanFeatureComponent (atomOwner ⟨2358,by decide⟩) 123 (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2358_valid endpointValue2359_valid endpointPass2358_10
theorem atomReplay2358 : Numerics.SpanFeatureBounds (atomOwner ⟨2358,by decide⟩) (atomSpan ⟨2358,by decide⟩) (atomLeft ⟨2358,by decide⟩) (atomRight ⟨2358,by decide⟩) := by
  have hs : atomSpan ⟨2358,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2358,by decide⟩ = (⟨3504160871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2358,by decide⟩ = (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2358_0_0j0
  · exact n2358_0_0j1
  · exact n2358_0_0j2
  · exact n2358_0_0j3
  · exact n2358_0_0j4
  · exact n2358_0_0j5
  · exact n2358_0_0j6
  · exact n2358_0_0j7
  · exact n2358_0_0j8
  · exact n2358_0_0j9
  · exact n2358_0_0j10
private theorem n2359_0_0j0 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t0
private theorem n2359_0_0j1 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t1
private theorem n2359_0_0j2 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t2
private theorem n2359_0_0j3 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t3
private theorem n2359_0_0j5 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t5
private theorem n2359_0_0j6 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2359_0_0v (fun _ => activeSpan123) n2359_0_0t6
private theorem n2359_0_0j7 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t7
private theorem n2359_0_0j8 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t8
private theorem n2359_0_0j9 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2359_0_0v (by simp) n2359_0_0t9
private theorem n2359_0_0j4 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2359_valid endpointValue2360_valid endpointPass2359_4
private theorem n2359_0_0j10 : SpanFeatureComponent (atomOwner ⟨2359,by decide⟩) 123 (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) (⟨438031907,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2359_valid endpointValue2360_valid endpointPass2359_10
theorem atomReplay2359 : Numerics.SpanFeatureBounds (atomOwner ⟨2359,by decide⟩) (atomSpan ⟨2359,by decide⟩) (atomLeft ⟨2359,by decide⟩) (atomRight ⟨2359,by decide⟩) := by
  have hs : atomSpan ⟨2359,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2359,by decide⟩ = (⟨1038283887,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2359,by decide⟩ = (⟨438031907,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2359_0_0j0
  · exact n2359_0_0j1
  · exact n2359_0_0j2
  · exact n2359_0_0j3
  · exact n2359_0_0j4
  · exact n2359_0_0j5
  · exact n2359_0_0j6
  · exact n2359_0_0j7
  · exact n2359_0_0j8
  · exact n2359_0_0j9
  · exact n2359_0_0j10
private theorem n2360_0_0j0 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t0
private theorem n2360_0_0j1 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t1
private theorem n2360_0_0j2 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t2
private theorem n2360_0_0j3 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t3
private theorem n2360_0_0j5 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t5
private theorem n2360_0_0j6 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2360_0_0v (fun _ => activeSpan123) n2360_0_0t6
private theorem n2360_0_0j7 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t7
private theorem n2360_0_0j8 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t8
private theorem n2360_0_0j9 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2360_0_0v (by simp) n2360_0_0t9
private theorem n2360_0_0j4 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2360_valid endpointValue2361_valid endpointPass2360_4
private theorem n2360_0_0j10 : SpanFeatureComponent (atomOwner ⟨2360,by decide⟩) 123 (⟨438031907,707788800,by decide,by decide⟩ : ℚ) (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2360_valid endpointValue2361_valid endpointPass2360_10
theorem atomReplay2360 : Numerics.SpanFeatureBounds (atomOwner ⟨2360,by decide⟩) (atomSpan ⟨2360,by decide⟩) (atomLeft ⟨2360,by decide⟩) (atomRight ⟨2360,by decide⟩) := by
  have hs : atomSpan ⟨2360,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2360,by decide⟩ = (⟨438031907,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2360,by decide⟩ = (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2360_0_0j0
  · exact n2360_0_0j1
  · exact n2360_0_0j2
  · exact n2360_0_0j3
  · exact n2360_0_0j4
  · exact n2360_0_0j5
  · exact n2360_0_0j6
  · exact n2360_0_0j7
  · exact n2360_0_0j8
  · exact n2360_0_0j9
  · exact n2360_0_0j10
private theorem n2361_0_0j0 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t0
private theorem n2361_0_0j1 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t1
private theorem n2361_0_0j2 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t2
private theorem n2361_0_0j3 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t3
private theorem n2361_0_0j5 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t5
private theorem n2361_0_0j6 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2361_0_0v (fun _ => activeSpan123) n2361_0_0t6
private theorem n2361_0_0j7 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t7
private theorem n2361_0_0j8 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t8
private theorem n2361_0_0j9 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2361_0_0v (by simp) n2361_0_0t9
private theorem n2361_0_0j4 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2361_valid endpointValue2362_valid endpointPass2361_4
private theorem n2361_0_0j10 : SpanFeatureComponent (atomOwner ⟨2361,by decide⟩) 123 (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) (⟨129790711,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2361_valid endpointValue2362_valid endpointPass2361_10
theorem atomReplay2361 : Numerics.SpanFeatureBounds (atomOwner ⟨2361,by decide⟩) (atomSpan ⟨2361,by decide⟩) (atomLeft ⟨2361,by decide⟩) (atomRight ⟨2361,by decide⟩) := by
  have hs : atomSpan ⟨2361,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2361,by decide⟩ = (⟨28034418259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2361,by decide⟩ = (⟨129790711,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2361_0_0j0
  · exact n2361_0_0j1
  · exact n2361_0_0j2
  · exact n2361_0_0j3
  · exact n2361_0_0j4
  · exact n2361_0_0j5
  · exact n2361_0_0j6
  · exact n2361_0_0j7
  · exact n2361_0_0j8
  · exact n2361_0_0j9
  · exact n2361_0_0j10
private theorem n2362_0_0j0 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t0
private theorem n2362_0_0j1 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t1
private theorem n2362_0_0j2 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t2
private theorem n2362_0_0j3 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t3
private theorem n2362_0_0j5 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t5
private theorem n2362_0_0j6 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2362_0_0v (fun _ => activeSpan123) n2362_0_0t6
private theorem n2362_0_0j7 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t7
private theorem n2362_0_0j8 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t8
private theorem n2362_0_0j9 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2362_0_0v (by simp) n2362_0_0t9
private theorem n2362_0_0j4 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2362_valid endpointValue2363_valid endpointPass2362_4
private theorem n2362_0_0j10 : SpanFeatureComponent (atomOwner ⟨2362,by decide⟩) 123 (⟨129790711,209715200,by decide,by decide⟩ : ℚ) (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2362_valid endpointValue2363_valid endpointPass2362_10
theorem atomReplay2362 : Numerics.SpanFeatureBounds (atomOwner ⟨2362,by decide⟩) (atomSpan ⟨2362,by decide⟩) (atomLeft ⟨2362,by decide⟩) (atomRight ⟨2362,by decide⟩) := by
  have hs : atomSpan ⟨2362,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2362,by decide⟩ = (⟨129790711,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2362,by decide⟩ = (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2362_0_0j0
  · exact n2362_0_0j1
  · exact n2362_0_0j2
  · exact n2362_0_0j3
  · exact n2362_0_0j4
  · exact n2362_0_0j5
  · exact n2362_0_0j6
  · exact n2362_0_0j7
  · exact n2362_0_0j8
  · exact n2362_0_0j9
  · exact n2362_0_0j10
private theorem n2363_0_0j0 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t0
private theorem n2363_0_0j1 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t1
private theorem n2363_0_0j2 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t2
private theorem n2363_0_0j3 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t3
private theorem n2363_0_0j5 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t5
private theorem n2363_0_0j6 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2363_0_0v (fun _ => activeSpan123) n2363_0_0t6
private theorem n2363_0_0j7 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t7
private theorem n2363_0_0j8 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t8
private theorem n2363_0_0j9 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2363_0_0v (by simp) n2363_0_0t9
private theorem n2363_0_0j4 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2363_valid endpointValue2364_valid endpointPass2363_4
private theorem n2363_0_0j10 : SpanFeatureComponent (atomOwner ⟨2363,by decide⟩) 123 (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) (⟨54756917,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2363_valid endpointValue2364_valid endpointPass2363_10
theorem atomReplay2363 : Numerics.SpanFeatureBounds (atomOwner ⟨2363,by decide⟩) (atomSpan ⟨2363,by decide⟩) (atomLeft ⟨2363,by decide⟩) (atomRight ⟨2363,by decide⟩) := by
  have hs : atomSpan ⟨2363,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2363,by decide⟩ = (⟨28035167993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2363,by decide⟩ = (⟨54756917,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2363_0_0j0
  · exact n2363_0_0j1
  · exact n2363_0_0j2
  · exact n2363_0_0j3
  · exact n2363_0_0j4
  · exact n2363_0_0j5
  · exact n2363_0_0j6
  · exact n2363_0_0j7
  · exact n2363_0_0j8
  · exact n2363_0_0j9
  · exact n2363_0_0j10
private theorem n2364_0_0j0 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t0
private theorem n2364_0_0j1 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t1
private theorem n2364_0_0j2 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t2
private theorem n2364_0_0j3 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t3
private theorem n2364_0_0j5 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t5
private theorem n2364_0_0j6 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2364_0_0v (fun _ => activeSpan123) n2364_0_0t6
private theorem n2364_0_0j7 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t7
private theorem n2364_0_0j8 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t8
private theorem n2364_0_0j9 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2364_0_0v (by simp) n2364_0_0t9
private theorem n2364_0_0j4 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2364_valid endpointValue2365_valid endpointPass2364_4
private theorem n2364_0_0j10 : SpanFeatureComponent (atomOwner ⟨2364,by decide⟩) 123 (⟨54756917,88473600,by decide,by decide⟩ : ℚ) (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2364_valid endpointValue2365_valid endpointPass2364_10
theorem atomReplay2364 : Numerics.SpanFeatureBounds (atomOwner ⟨2364,by decide⟩) (atomSpan ⟨2364,by decide⟩) (atomLeft ⟨2364,by decide⟩) (atomRight ⟨2364,by decide⟩) := by
  have hs : atomSpan ⟨2364,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2364,by decide⟩ = (⟨54756917,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2364,by decide⟩ = (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2364_0_0j0
  · exact n2364_0_0j1
  · exact n2364_0_0j2
  · exact n2364_0_0j3
  · exact n2364_0_0j4
  · exact n2364_0_0j5
  · exact n2364_0_0j6
  · exact n2364_0_0j7
  · exact n2364_0_0j8
  · exact n2364_0_0j9
  · exact n2364_0_0j10
private theorem n2365_0_0j0 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t0
private theorem n2365_0_0j1 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t1
private theorem n2365_0_0j2 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t2
private theorem n2365_0_0j3 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t3
private theorem n2365_0_0j5 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t5
private theorem n2365_0_0j6 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2365_0_0v (fun _ => activeSpan123) n2365_0_0t6
private theorem n2365_0_0j7 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t7
private theorem n2365_0_0j8 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t8
private theorem n2365_0_0j9 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2365_0_0v (by simp) n2365_0_0t9
private theorem n2365_0_0j4 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2365_valid endpointValue2366_valid endpointPass2365_4
private theorem n2365_0_0j10 : SpanFeatureComponent (atomOwner ⟨2365,by decide⟩) 123 (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2365_valid endpointValue2366_valid endpointPass2365_10
theorem atomReplay2365 : Numerics.SpanFeatureBounds (atomOwner ⟨2365,by decide⟩) (atomSpan ⟨2365,by decide⟩) (atomLeft ⟨2365,by decide⟩) (atomRight ⟨2365,by decide⟩) := by
  have hs : atomSpan ⟨2365,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2365,by decide⟩ = (⟨1038367189,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2365,by decide⟩ = (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2365_0_0j0
  · exact n2365_0_0j1
  · exact n2365_0_0j2
  · exact n2365_0_0j3
  · exact n2365_0_0j4
  · exact n2365_0_0j5
  · exact n2365_0_0j6
  · exact n2365_0_0j7
  · exact n2365_0_0j8
  · exact n2365_0_0j9
  · exact n2365_0_0j10
private theorem n2366_0_0j0 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t0
private theorem n2366_0_0j1 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t1
private theorem n2366_0_0j2 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t2
private theorem n2366_0_0j3 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t3
private theorem n2366_0_0j5 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t5
private theorem n2366_0_0j6 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2366_0_0v (fun _ => activeSpan123) n2366_0_0t6
private theorem n2366_0_0j7 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t7
private theorem n2366_0_0j8 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t8
private theorem n2366_0_0j9 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2366_0_0v (by simp) n2366_0_0t9
private theorem n2366_0_0j4 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2366_valid endpointValue2367_valid endpointPass2366_4
private theorem n2366_0_0j10 : SpanFeatureComponent (atomOwner ⟨2366,by decide⟩) 123 (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2366_valid endpointValue2367_valid endpointPass2366_10
theorem atomReplay2366 : Numerics.SpanFeatureBounds (atomOwner ⟨2366,by decide⟩) (atomSpan ⟨2366,by decide⟩) (atomLeft ⟨2366,by decide⟩) (atomRight ⟨2366,by decide⟩) := by
  have hs : atomSpan ⟨2366,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2366,by decide⟩ = (⟨3504535723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2366,by decide⟩ = (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2366_0_0j0
  · exact n2366_0_0j1
  · exact n2366_0_0j2
  · exact n2366_0_0j3
  · exact n2366_0_0j4
  · exact n2366_0_0j5
  · exact n2366_0_0j6
  · exact n2366_0_0j7
  · exact n2366_0_0j8
  · exact n2366_0_0j9
  · exact n2366_0_0j10
private theorem n2367_0_0j0 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t0
private theorem n2367_0_0j1 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t1
private theorem n2367_0_0j2 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t2
private theorem n2367_0_0j3 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t3
private theorem n2367_0_0j5 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t5
private theorem n2367_0_0j6 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2367_0_0v (fun _ => activeSpan123) n2367_0_0t6
private theorem n2367_0_0j7 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t7
private theorem n2367_0_0j8 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t8
private theorem n2367_0_0j9 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2367_0_0v (by simp) n2367_0_0t9
private theorem n2367_0_0j4 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2367_valid endpointValue2368_valid endpointPass2367_4
private theorem n2367_0_0j10 : SpanFeatureComponent (atomOwner ⟨2367,by decide⟩) 123 (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) (⟨16225131,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2367_valid endpointValue2368_valid endpointPass2367_10
theorem atomReplay2367 : Numerics.SpanFeatureBounds (atomOwner ⟨2367,by decide⟩) (atomSpan ⟨2367,by decide⟩) (atomLeft ⟨2367,by decide⟩) (atomRight ⟨2367,by decide⟩) := by
  have hs : atomSpan ⟨2367,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2367,by decide⟩ = (⟨28036656541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2367,by decide⟩ = (⟨16225131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2367_0_0j0
  · exact n2367_0_0j1
  · exact n2367_0_0j2
  · exact n2367_0_0j3
  · exact n2367_0_0j4
  · exact n2367_0_0j5
  · exact n2367_0_0j6
  · exact n2367_0_0j7
  · exact n2367_0_0j8
  · exact n2367_0_0j9
  · exact n2367_0_0j10

theorem replayPart73 : CoversIndices AtomReplayed 2336 2368 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2336 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2336
  · intro h
    exact atomReplay2337
  · intro h
    exact atomReplay2338
  · intro h
    exact atomReplay2339
  · intro h
    exact atomReplay2340
  · intro h
    exact atomReplay2341
  · intro h
    exact atomReplay2342
  · intro h
    exact atomReplay2343
  · intro h
    exact atomReplay2344
  · intro h
    exact atomReplay2345
  · intro h
    exact atomReplay2346
  · intro h
    exact atomReplay2347
  · intro h
    exact atomReplay2348
  · intro h
    exact atomReplay2349
  · intro h
    exact atomReplay2350
  · intro h
    exact atomReplay2351
  · intro h
    exact atomReplay2352
  · intro h
    exact atomReplay2353
  · intro h
    exact atomReplay2354
  · intro h
    exact atomReplay2355
  · intro h
    exact atomReplay2356
  · intro h
    exact atomReplay2357
  · intro h
    exact atomReplay2358
  · intro h
    exact atomReplay2359
  · intro h
    exact atomReplay2360
  · intro h
    exact atomReplay2361
  · intro h
    exact atomReplay2362
  · intro h
    exact atomReplay2363
  · intro h
    exact atomReplay2364
  · intro h
    exact atomReplay2365
  · intro h
    exact atomReplay2366
  · intro h
    exact atomReplay2367
end Frankl.CertificateFeature
