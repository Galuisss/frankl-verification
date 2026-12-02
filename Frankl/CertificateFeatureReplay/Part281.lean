import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part281
import Frankl.CertificateFeatureReplay.Part279
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8992_0_0j0 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t0
private theorem n8992_0_0j1 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t1
private theorem n8992_0_0j2 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t2
private theorem n8992_0_0j3 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t3
private theorem n8992_0_0j5 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t5
private theorem n8992_0_0j6 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8992_0_0v (fun _ => activeSpan134) n8992_0_0t6
private theorem n8992_0_0j7 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t7
private theorem n8992_0_0j8 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t8
private theorem n8992_0_0j9 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8992_0_0v (by simp) n8992_0_0t9
private theorem n8992_0_0j4 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8992_valid endpointValue8993_valid endpointPass8992_4
private theorem n8992_0_0j10 : SpanFeatureComponent (atomOwner ⟨8992,by decide⟩) 134 (⟨225970771,335544320,by decide,by decide⟩ : ℚ) (⟨476663543,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8992_valid endpointValue8993_valid endpointPass8992_10
theorem atomReplay8992 : Numerics.SpanFeatureBounds (atomOwner ⟨8992,by decide⟩) (atomSpan ⟨8992,by decide⟩) (atomLeft ⟨8992,by decide⟩) (atomRight ⟨8992,by decide⟩) := by
  have hs : atomSpan ⟨8992,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8992,by decide⟩ = (⟨225970771,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8992,by decide⟩ = (⟨476663543,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8992_0_0j0
  · exact n8992_0_0j1
  · exact n8992_0_0j2
  · exact n8992_0_0j3
  · exact n8992_0_0j4
  · exact n8992_0_0j5
  · exact n8992_0_0j6
  · exact n8992_0_0j7
  · exact n8992_0_0j8
  · exact n8992_0_0j9
  · exact n8992_0_0j10
private theorem n8993_0_0j0 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t0
private theorem n8993_0_0j1 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t1
private theorem n8993_0_0j2 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t2
private theorem n8993_0_0j3 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t3
private theorem n8993_0_0j5 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t5
private theorem n8993_0_0j6 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8993_0_0v (fun _ => activeSpan134) n8993_0_0t6
private theorem n8993_0_0j7 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t7
private theorem n8993_0_0j8 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t8
private theorem n8993_0_0j9 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8993_0_0v (by simp) n8993_0_0t9
private theorem n8993_0_0j4 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8993_valid endpointValue8994_valid endpointPass8993_4
private theorem n8993_0_0j10 : SpanFeatureComponent (atomOwner ⟨8993,by decide⟩) 134 (⟨476663543,707788800,by decide,by decide⟩ : ℚ) (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8993_valid endpointValue8994_valid endpointPass8993_10
theorem atomReplay8993 : Numerics.SpanFeatureBounds (atomOwner ⟨8993,by decide⟩) (atomSpan ⟨8993,by decide⟩) (atomLeft ⟨8993,by decide⟩) (atomRight ⟨8993,by decide⟩) := by
  have hs : atomSpan ⟨8993,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8993,by decide⟩ = (⟨476663543,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8993,by decide⟩ = (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8993_0_0j0
  · exact n8993_0_0j1
  · exact n8993_0_0j2
  · exact n8993_0_0j3
  · exact n8993_0_0j4
  · exact n8993_0_0j5
  · exact n8993_0_0j6
  · exact n8993_0_0j7
  · exact n8993_0_0j8
  · exact n8993_0_0j9
  · exact n8993_0_0j10
private theorem n8994_0_0j0 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t0
private theorem n8994_0_0j1 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t1
private theorem n8994_0_0j2 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t2
private theorem n8994_0_0j3 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t3
private theorem n8994_0_0j5 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t5
private theorem n8994_0_0j6 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8994_0_0v (fun _ => activeSpan134) n8994_0_0t6
private theorem n8994_0_0j7 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t7
private theorem n8994_0_0j8 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t8
private theorem n8994_0_0j9 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8994_0_0v (by simp) n8994_0_0t9
private theorem n8994_0_0j4 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8994_valid endpointValue8995_valid endpointPass8994_4
private theorem n8994_0_0j10 : SpanFeatureComponent (atomOwner ⟨8994,by decide⟩) 134 (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) (⟨28247491,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8994_valid endpointValue8995_valid endpointPass8994_10
theorem atomReplay8994 : Numerics.SpanFeatureBounds (atomOwner ⟨8994,by decide⟩) (atomSpan ⟨8994,by decide⟩) (atomLeft ⟨8994,by decide⟩) (atomRight ⟨8994,by decide⟩) := by
  have hs : atomSpan ⟨8994,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8994,by decide⟩ = (⟨30506878819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8994,by decide⟩ = (⟨28247491,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8994_0_0j0
  · exact n8994_0_0j1
  · exact n8994_0_0j2
  · exact n8994_0_0j3
  · exact n8994_0_0j4
  · exact n8994_0_0j5
  · exact n8994_0_0j6
  · exact n8994_0_0j7
  · exact n8994_0_0j8
  · exact n8994_0_0j9
  · exact n8994_0_0j10
private theorem n8995_0_0j0 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t0
private theorem n8995_0_0j1 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t1
private theorem n8995_0_0j2 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t2
private theorem n8995_0_0j3 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t3
private theorem n8995_0_0j5 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t5
private theorem n8995_0_0j6 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8995_0_0v (fun _ => activeSpan134) n8995_0_0t6
private theorem n8995_0_0j7 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t7
private theorem n8995_0_0j8 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t8
private theorem n8995_0_0j9 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8995_0_0v (by simp) n8995_0_0t9
private theorem n8995_0_0j4 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8995_valid endpointValue8996_valid endpointPass8995_4
private theorem n8995_0_0j10 : SpanFeatureComponent (atomOwner ⟨8995,by decide⟩) 134 (⟨28247491,41943040,by decide,by decide⟩ : ℚ) (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8995_valid endpointValue8996_valid endpointPass8995_10
theorem atomReplay8995 : Numerics.SpanFeatureBounds (atomOwner ⟨8995,by decide⟩) (atomSpan ⟨8995,by decide⟩) (atomLeft ⟨8995,by decide⟩) (atomRight ⟨8995,by decide⟩) := by
  have hs : atomSpan ⟨8995,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8995,by decide⟩ = (⟨28247491,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8995,by decide⟩ = (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8995_0_0j0
  · exact n8995_0_0j1
  · exact n8995_0_0j2
  · exact n8995_0_0j3
  · exact n8995_0_0j4
  · exact n8995_0_0j5
  · exact n8995_0_0j6
  · exact n8995_0_0j7
  · exact n8995_0_0j8
  · exact n8995_0_0j9
  · exact n8995_0_0j10
private theorem n8996_0_0j0 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t0
private theorem n8996_0_0j1 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t1
private theorem n8996_0_0j2 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t2
private theorem n8996_0_0j3 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t3
private theorem n8996_0_0j5 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t5
private theorem n8996_0_0j6 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8996_0_0v (fun _ => activeSpan134) n8996_0_0t6
private theorem n8996_0_0j7 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t7
private theorem n8996_0_0j8 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t8
private theorem n8996_0_0j9 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8996_0_0v (by simp) n8996_0_0t9
private theorem n8996_0_0j4 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8996_valid endpointValue8997_valid endpointPass8996_4
private theorem n8996_0_0j10 : SpanFeatureComponent (atomOwner ⟨8996,by decide⟩) 134 (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) (⟨11917231,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8996_valid endpointValue8997_valid endpointPass8996_10
theorem atomReplay8996 : Numerics.SpanFeatureBounds (atomOwner ⟨8996,by decide⟩) (atomSpan ⟨8996,by decide⟩) (atomLeft ⟨8996,by decide⟩) (atomRight ⟨8996,by decide⟩) := by
  have hs : atomSpan ⟨8996,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8996,by decide⟩ = (⟨30507701129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8996,by decide⟩ = (⟨11917231,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8996_0_0j0
  · exact n8996_0_0j1
  · exact n8996_0_0j2
  · exact n8996_0_0j3
  · exact n8996_0_0j4
  · exact n8996_0_0j5
  · exact n8996_0_0j6
  · exact n8996_0_0j7
  · exact n8996_0_0j8
  · exact n8996_0_0j9
  · exact n8996_0_0j10
private theorem n8997_0_0j0 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t0
private theorem n8997_0_0j1 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t1
private theorem n8997_0_0j2 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t2
private theorem n8997_0_0j3 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t3
private theorem n8997_0_0j5 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t5
private theorem n8997_0_0j6 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8997_0_0v (fun _ => activeSpan134) n8997_0_0t6
private theorem n8997_0_0j7 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t7
private theorem n8997_0_0j8 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t8
private theorem n8997_0_0j9 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8997_0_0v (by simp) n8997_0_0t9
private theorem n8997_0_0j4 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8997_valid endpointValue8998_valid endpointPass8997_4
private theorem n8997_0_0j10 : SpanFeatureComponent (atomOwner ⟨8997,by decide⟩) 134 (⟨11917231,17694720,by decide,by decide⟩ : ℚ) (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8997_valid endpointValue8998_valid endpointPass8997_10
theorem atomReplay8997 : Numerics.SpanFeatureBounds (atomOwner ⟨8997,by decide⟩) (atomSpan ⟨8997,by decide⟩) (atomLeft ⟨8997,by decide⟩) (atomRight ⟨8997,by decide⟩) := by
  have hs : atomSpan ⟨8997,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8997,by decide⟩ = (⟨11917231,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8997,by decide⟩ = (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8997_0_0j0
  · exact n8997_0_0j1
  · exact n8997_0_0j2
  · exact n8997_0_0j3
  · exact n8997_0_0j4
  · exact n8997_0_0j5
  · exact n8997_0_0j6
  · exact n8997_0_0j7
  · exact n8997_0_0j8
  · exact n8997_0_0j9
  · exact n8997_0_0j10
private theorem n8998_0_0j0 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t0
private theorem n8998_0_0j1 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t1
private theorem n8998_0_0j2 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t2
private theorem n8998_0_0j3 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t3
private theorem n8998_0_0j5 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t5
private theorem n8998_0_0j6 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8998_0_0v (fun _ => activeSpan134) n8998_0_0t6
private theorem n8998_0_0j7 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t7
private theorem n8998_0_0j8 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t8
private theorem n8998_0_0j9 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8998_0_0v (by simp) n8998_0_0t9
private theorem n8998_0_0j4 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8998_valid endpointValue8999_valid endpointPass8998_4
private theorem n8998_0_0j10 : SpanFeatureComponent (atomOwner ⟨8998,by decide⟩) 134 (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8998_valid endpointValue8999_valid endpointPass8998_10
theorem atomReplay8998 : Numerics.SpanFeatureBounds (atomOwner ⟨8998,by decide⟩) (atomSpan ⟨8998,by decide⟩) (atomLeft ⟨8998,by decide⟩) (atomRight ⟨8998,by decide⟩) := by
  have hs : atomSpan ⟨8998,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8998,by decide⟩ = (⟨1129945221,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8998,by decide⟩ = (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8998_0_0j0
  · exact n8998_0_0j1
  · exact n8998_0_0j2
  · exact n8998_0_0j3
  · exact n8998_0_0j4
  · exact n8998_0_0j5
  · exact n8998_0_0j6
  · exact n8998_0_0j7
  · exact n8998_0_0j8
  · exact n8998_0_0j9
  · exact n8998_0_0j10
private theorem n8999_0_0j0 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t0
private theorem n8999_0_0j1 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t1
private theorem n8999_0_0j2 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t2
private theorem n8999_0_0j3 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t3
private theorem n8999_0_0j5 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t5
private theorem n8999_0_0j6 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8999_0_0v (fun _ => activeSpan134) n8999_0_0t6
private theorem n8999_0_0j7 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t7
private theorem n8999_0_0j8 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t8
private theorem n8999_0_0j9 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8999_0_0v (by simp) n8999_0_0t9
private theorem n8999_0_0j4 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8999_valid endpointValue9000_valid endpointPass8999_4
private theorem n8999_0_0j10 : SpanFeatureComponent (atomOwner ⟨8999,by decide⟩) 134 (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8999_valid endpointValue9000_valid endpointPass8999_10
theorem atomReplay8999 : Numerics.SpanFeatureBounds (atomOwner ⟨8999,by decide⟩) (atomSpan ⟨8999,by decide⟩) (atomLeft ⟨8999,by decide⟩) (atomRight ⟨8999,by decide⟩) := by
  have hs : atomSpan ⟨8999,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8999,by decide⟩ = (⟨3813616243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8999,by decide⟩ = (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8999_0_0j0
  · exact n8999_0_0j1
  · exact n8999_0_0j2
  · exact n8999_0_0j3
  · exact n8999_0_0j4
  · exact n8999_0_0j5
  · exact n8999_0_0j6
  · exact n8999_0_0j7
  · exact n8999_0_0j8
  · exact n8999_0_0j9
  · exact n8999_0_0j10
private theorem n9000_0_0j0 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t0
private theorem n9000_0_0j1 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t1
private theorem n9000_0_0j2 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t2
private theorem n9000_0_0j3 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t3
private theorem n9000_0_0j5 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t5
private theorem n9000_0_0j6 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9000_0_0v (fun _ => activeSpan134) n9000_0_0t6
private theorem n9000_0_0j7 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t7
private theorem n9000_0_0j8 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t8
private theorem n9000_0_0j9 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9000_0_0v (by simp) n9000_0_0t9
private theorem n9000_0_0j4 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9000_valid endpointValue9001_valid endpointPass9000_4
private theorem n9000_0_0j10 : SpanFeatureComponent (atomOwner ⟨9000,by decide⟩) 134 (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) (⟨17656103,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9000_valid endpointValue9001_valid endpointPass9000_10
theorem atomReplay9000 : Numerics.SpanFeatureBounds (atomOwner ⟨9000,by decide⟩) (atomSpan ⟨9000,by decide⟩) (atomLeft ⟨9000,by decide⟩) (atomRight ⟨9000,by decide⟩) := by
  have hs : atomSpan ⟨9000,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9000,by decide⟩ = (⟨6101867657,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9000,by decide⟩ = (⟨17656103,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9000_0_0j0
  · exact n9000_0_0j1
  · exact n9000_0_0j2
  · exact n9000_0_0j3
  · exact n9000_0_0j4
  · exact n9000_0_0j5
  · exact n9000_0_0j6
  · exact n9000_0_0j7
  · exact n9000_0_0j8
  · exact n9000_0_0j9
  · exact n9000_0_0j10
private theorem n9001_0_0j0 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t0
private theorem n9001_0_0j1 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t1
private theorem n9001_0_0j2 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t2
private theorem n9001_0_0j3 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t3
private theorem n9001_0_0j5 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t5
private theorem n9001_0_0j6 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9001_0_0v (fun _ => activeSpan134) n9001_0_0t6
private theorem n9001_0_0j7 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t7
private theorem n9001_0_0j8 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t8
private theorem n9001_0_0j9 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9001_0_0v (by simp) n9001_0_0t9
private theorem n9001_0_0j4 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9001_valid endpointValue9002_valid endpointPass9001_4
private theorem n9001_0_0j10 : SpanFeatureComponent (atomOwner ⟨9001,by decide⟩) 134 (⟨17656103,26214400,by decide,by decide⟩ : ℚ) (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9001_valid endpointValue9002_valid endpointPass9001_10
theorem atomReplay9001 : Numerics.SpanFeatureBounds (atomOwner ⟨9001,by decide⟩) (atomSpan ⟨9001,by decide⟩) (atomLeft ⟨9001,by decide⟩) (atomRight ⟨9001,by decide⟩) := by
  have hs : atomSpan ⟨9001,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9001,by decide⟩ = (⟨17656103,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9001,by decide⟩ = (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9001_0_0j0
  · exact n9001_0_0j1
  · exact n9001_0_0j2
  · exact n9001_0_0j3
  · exact n9001_0_0j4
  · exact n9001_0_0j5
  · exact n9001_0_0j6
  · exact n9001_0_0j7
  · exact n9001_0_0j8
  · exact n9001_0_0j9
  · exact n9001_0_0j10
private theorem n9002_0_0j0 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t0
private theorem n9002_0_0j1 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t1
private theorem n9002_0_0j2 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t2
private theorem n9002_0_0j3 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t3
private theorem n9002_0_0j5 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t5
private theorem n9002_0_0j6 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9002_0_0v (fun _ => activeSpan134) n9002_0_0t6
private theorem n9002_0_0j7 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t7
private theorem n9002_0_0j8 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t8
private theorem n9002_0_0j9 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9002_0_0v (by simp) n9002_0_0t9
private theorem n9002_0_0j4 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9002_valid endpointValue9003_valid endpointPass9002_4
private theorem n9002_0_0j10 : SpanFeatureComponent (atomOwner ⟨9002,by decide⟩) 134 (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9002_valid endpointValue9003_valid endpointPass9002_10
theorem atomReplay9002 : Numerics.SpanFeatureBounds (atomOwner ⟨9002,by decide⟩) (atomSpan ⟨9002,by decide⟩) (atomLeft ⟨9002,by decide⟩) (atomRight ⟨9002,by decide⟩) := by
  have hs : atomSpan ⟨9002,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9002,by decide⟩ = (⟨6102030607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9002,by decide⟩ = (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9002_0_0j0
  · exact n9002_0_0j1
  · exact n9002_0_0j2
  · exact n9002_0_0j3
  · exact n9002_0_0j4
  · exact n9002_0_0j5
  · exact n9002_0_0j6
  · exact n9002_0_0j7
  · exact n9002_0_0j8
  · exact n9002_0_0j9
  · exact n9002_0_0j10
private theorem n9003_0_0j0 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t0
private theorem n9003_0_0j1 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t1
private theorem n9003_0_0j2 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t2
private theorem n9003_0_0j3 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t3
private theorem n9003_0_0j5 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t5
private theorem n9003_0_0j6 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9003_0_0v (fun _ => activeSpan134) n9003_0_0t6
private theorem n9003_0_0j7 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t7
private theorem n9003_0_0j8 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t8
private theorem n9003_0_0j9 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9003_0_0v (by simp) n9003_0_0t9
private theorem n9003_0_0j4 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9003_valid endpointValue9004_valid endpointPass9003_4
private theorem n9003_0_0j10 : SpanFeatureComponent (atomOwner ⟨9003,by decide⟩) 134 (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9003_valid endpointValue9004_valid endpointPass9003_10
theorem atomReplay9003 : Numerics.SpanFeatureBounds (atomOwner ⟨9003,by decide⟩) (atomSpan ⟨9003,by decide⟩) (atomLeft ⟨9003,by decide⟩) (atomRight ⟨9003,by decide⟩) := by
  have hs : atomSpan ⟨9003,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9003,by decide⟩ = (⟨3813819929,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9003,by decide⟩ = (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9003_0_0j0
  · exact n9003_0_0j1
  · exact n9003_0_0j2
  · exact n9003_0_0j3
  · exact n9003_0_0j4
  · exact n9003_0_0j5
  · exact n9003_0_0j6
  · exact n9003_0_0j7
  · exact n9003_0_0j8
  · exact n9003_0_0j9
  · exact n9003_0_0j10
private theorem n9004_0_0j0 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t0
private theorem n9004_0_0j1 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t1
private theorem n9004_0_0j2 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t2
private theorem n9004_0_0j3 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t3
private theorem n9004_0_0j5 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t5
private theorem n9004_0_0j6 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9004_0_0v (fun _ => activeSpan134) n9004_0_0t6
private theorem n9004_0_0j7 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t7
private theorem n9004_0_0j8 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t8
private theorem n9004_0_0j9 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9004_0_0v (by simp) n9004_0_0t9
private theorem n9004_0_0j4 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9004_valid endpointValue9005_valid endpointPass9004_4
private theorem n9004_0_0j10 : SpanFeatureComponent (atomOwner ⟨9004,by decide⟩) 134 (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) (⟨1489813,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9004_valid endpointValue9005_valid endpointPass9004_10
theorem atomReplay9004 : Numerics.SpanFeatureBounds (atomOwner ⟨9004,by decide⟩) (atomSpan ⟨9004,by decide⟩) (atomLeft ⟨9004,by decide⟩) (atomRight ⟨9004,by decide⟩) := by
  have hs : atomSpan ⟨9004,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9004,by decide⟩ = (⟨1130035747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9004,by decide⟩ = (⟨1489813,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9004_0_0j0
  · exact n9004_0_0j1
  · exact n9004_0_0j2
  · exact n9004_0_0j3
  · exact n9004_0_0j4
  · exact n9004_0_0j5
  · exact n9004_0_0j6
  · exact n9004_0_0j7
  · exact n9004_0_0j8
  · exact n9004_0_0j9
  · exact n9004_0_0j10
private theorem n9005_0_0j0 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t0
private theorem n9005_0_0j1 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t1
private theorem n9005_0_0j2 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t2
private theorem n9005_0_0j3 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t3
private theorem n9005_0_0j5 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t5
private theorem n9005_0_0j6 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9005_0_0v (fun _ => activeSpan134) n9005_0_0t6
private theorem n9005_0_0j7 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t7
private theorem n9005_0_0j8 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t8
private theorem n9005_0_0j9 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9005_0_0v (by simp) n9005_0_0t9
private theorem n9005_0_0j4 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9005_valid endpointValue9006_valid endpointPass9005_4
private theorem n9005_0_0j10 : SpanFeatureComponent (atomOwner ⟨9005,by decide⟩) 134 (⟨1489813,2211840,by decide,by decide⟩ : ℚ) (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9005_valid endpointValue9006_valid endpointPass9005_10
theorem atomReplay9005 : Numerics.SpanFeatureBounds (atomOwner ⟨9005,by decide⟩) (atomSpan ⟨9005,by decide⟩) (atomLeft ⟨9005,by decide⟩) (atomRight ⟨9005,by decide⟩) := by
  have hs : atomSpan ⟨9005,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9005,by decide⟩ = (⟨1489813,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9005,by decide⟩ = (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9005_0_0j0
  · exact n9005_0_0j1
  · exact n9005_0_0j2
  · exact n9005_0_0j3
  · exact n9005_0_0j4
  · exact n9005_0_0j5
  · exact n9005_0_0j6
  · exact n9005_0_0j7
  · exact n9005_0_0j8
  · exact n9005_0_0j9
  · exact n9005_0_0j10
private theorem n9006_0_0j0 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t0
private theorem n9006_0_0j1 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t1
private theorem n9006_0_0j2 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t2
private theorem n9006_0_0j3 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t3
private theorem n9006_0_0j5 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t5
private theorem n9006_0_0j6 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9006_0_0v (fun _ => activeSpan134) n9006_0_0t6
private theorem n9006_0_0j7 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t7
private theorem n9006_0_0j8 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t8
private theorem n9006_0_0j9 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9006_0_0v (by simp) n9006_0_0t9
private theorem n9006_0_0j4 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9006_valid endpointValue9007_valid endpointPass9006_4
private theorem n9006_0_0j10 : SpanFeatureComponent (atomOwner ⟨9006,by decide⟩) 134 (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) (⟨28252017,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9006_valid endpointValue9007_valid endpointPass9006_10
theorem atomReplay9006 : Numerics.SpanFeatureBounds (atomOwner ⟨9006,by decide⟩) (atomSpan ⟨9006,by decide⟩) (atomLeft ⟨9006,by decide⟩) (atomRight ⟨9006,by decide⟩) := by
  have hs : atomSpan ⟨9006,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9006,by decide⟩ = (⟨30511774639,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9006,by decide⟩ = (⟨28252017,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9006_0_0j0
  · exact n9006_0_0j1
  · exact n9006_0_0j2
  · exact n9006_0_0j3
  · exact n9006_0_0j4
  · exact n9006_0_0j5
  · exact n9006_0_0j6
  · exact n9006_0_0j7
  · exact n9006_0_0j8
  · exact n9006_0_0j9
  · exact n9006_0_0j10
private theorem n9007_0_0j0 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t0
private theorem n9007_0_0j1 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t1
private theorem n9007_0_0j2 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t2
private theorem n9007_0_0j3 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t3
private theorem n9007_0_0j5 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t5
private theorem n9007_0_0j6 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9007_0_0v (fun _ => activeSpan134) n9007_0_0t6
private theorem n9007_0_0j7 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t7
private theorem n9007_0_0j8 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t8
private theorem n9007_0_0j9 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9007_0_0v (by simp) n9007_0_0t9
private theorem n9007_0_0j4 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9007_valid endpointValue9008_valid endpointPass9007_4
private theorem n9007_0_0j10 : SpanFeatureComponent (atomOwner ⟨9007,by decide⟩) 134 (⟨28252017,41943040,by decide,by decide⟩ : ℚ) (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9007_valid endpointValue9008_valid endpointPass9007_10
theorem atomReplay9007 : Numerics.SpanFeatureBounds (atomOwner ⟨9007,by decide⟩) (atomSpan ⟨9007,by decide⟩) (atomLeft ⟨9007,by decide⟩) (atomRight ⟨9007,by decide⟩) := by
  have hs : atomSpan ⟨9007,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9007,by decide⟩ = (⟨28252017,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9007,by decide⟩ = (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9007_0_0j0
  · exact n9007_0_0j1
  · exact n9007_0_0j2
  · exact n9007_0_0j3
  · exact n9007_0_0j4
  · exact n9007_0_0j5
  · exact n9007_0_0j6
  · exact n9007_0_0j7
  · exact n9007_0_0j8
  · exact n9007_0_0j9
  · exact n9007_0_0j10
private theorem n9008_0_0j0 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t0
private theorem n9008_0_0j1 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t1
private theorem n9008_0_0j2 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t2
private theorem n9008_0_0j3 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t3
private theorem n9008_0_0j5 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t5
private theorem n9008_0_0j6 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9008_0_0v (fun _ => activeSpan134) n9008_0_0t6
private theorem n9008_0_0j7 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t7
private theorem n9008_0_0j8 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t8
private theorem n9008_0_0j9 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9008_0_0v (by simp) n9008_0_0t9
private theorem n9008_0_0j4 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9008_valid endpointValue9009_valid endpointPass9008_4
private theorem n9008_0_0j10 : SpanFeatureComponent (atomOwner ⟨9008,by decide⟩) 134 (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) (⟨476765371,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9008_valid endpointValue9009_valid endpointPass9008_10
theorem atomReplay9008 : Numerics.SpanFeatureBounds (atomOwner ⟨9008,by decide⟩) (atomSpan ⟨9008,by decide⟩) (atomLeft ⟨9008,by decide⟩) (atomRight ⟨9008,by decide⟩) := by
  have hs : atomSpan ⟨9008,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9008,by decide⟩ = (⟨30512581397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9008,by decide⟩ = (⟨476765371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9008_0_0j0
  · exact n9008_0_0j1
  · exact n9008_0_0j2
  · exact n9008_0_0j3
  · exact n9008_0_0j4
  · exact n9008_0_0j5
  · exact n9008_0_0j6
  · exact n9008_0_0j7
  · exact n9008_0_0j8
  · exact n9008_0_0j9
  · exact n9008_0_0j10
private theorem n9009_0_0j0 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t0
private theorem n9009_0_0j1 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t1
private theorem n9009_0_0j2 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t2
private theorem n9009_0_0j3 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t3
private theorem n9009_0_0j5 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t5
private theorem n9009_0_0j6 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9009_0_0v (fun _ => activeSpan134) n9009_0_0t6
private theorem n9009_0_0j7 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t7
private theorem n9009_0_0j8 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t8
private theorem n9009_0_0j9 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9009_0_0v (by simp) n9009_0_0t9
private theorem n9009_0_0j4 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9009_valid endpointValue9010_valid endpointPass9009_4
private theorem n9009_0_0j10 : SpanFeatureComponent (atomOwner ⟨9009,by decide⟩) 134 (⟨476765371,707788800,by decide,by decide⟩ : ℚ) (⟨226025077,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9009_valid endpointValue9010_valid endpointPass9009_10
theorem atomReplay9009 : Numerics.SpanFeatureBounds (atomOwner ⟨9009,by decide⟩) (atomSpan ⟨9009,by decide⟩) (atomLeft ⟨9009,by decide⟩) (atomRight ⟨9009,by decide⟩) := by
  have hs : atomSpan ⟨9009,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9009,by decide⟩ = (⟨476765371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9009,by decide⟩ = (⟨226025077,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9009_0_0j0
  · exact n9009_0_0j1
  · exact n9009_0_0j2
  · exact n9009_0_0j3
  · exact n9009_0_0j4
  · exact n9009_0_0j5
  · exact n9009_0_0j6
  · exact n9009_0_0j7
  · exact n9009_0_0j8
  · exact n9009_0_0j9
  · exact n9009_0_0j10
private theorem n9010_0_0j0 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t0
private theorem n9010_0_0j1 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t1
private theorem n9010_0_0j2 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t2
private theorem n9010_0_0j3 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t3
private theorem n9010_0_0j5 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t5
private theorem n9010_0_0j6 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9010_0_0v (fun _ => activeSpan134) n9010_0_0t6
private theorem n9010_0_0j7 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t7
private theorem n9010_0_0j8 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t8
private theorem n9010_0_0j9 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9010_0_0v (by simp) n9010_0_0t9
private theorem n9010_0_0j4 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9010_valid endpointValue9011_valid endpointPass9010_4
private theorem n9010_0_0j10 : SpanFeatureComponent (atomOwner ⟨9010,by decide⟩) 134 (⟨226025077,335544320,by decide,by decide⟩ : ℚ) (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9010_valid endpointValue9011_valid endpointPass9010_10
theorem atomReplay9010 : Numerics.SpanFeatureBounds (atomOwner ⟨9010,by decide⟩) (atomSpan ⟨9010,by decide⟩) (atomLeft ⟨9010,by decide⟩) (atomRight ⟨9010,by decide⟩) := by
  have hs : atomSpan ⟨9010,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9010,by decide⟩ = (⟨226025077,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9010,by decide⟩ = (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9010_0_0j0
  · exact n9010_0_0j1
  · exact n9010_0_0j2
  · exact n9010_0_0j3
  · exact n9010_0_0j4
  · exact n9010_0_0j5
  · exact n9010_0_0j6
  · exact n9010_0_0j7
  · exact n9010_0_0j8
  · exact n9010_0_0j9
  · exact n9010_0_0j10
private theorem n9011_0_0j0 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t0
private theorem n9011_0_0j1 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t1
private theorem n9011_0_0j2 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t2
private theorem n9011_0_0j3 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t3
private theorem n9011_0_0j5 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t5
private theorem n9011_0_0j6 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9011_0_0v (fun _ => activeSpan134) n9011_0_0t6
private theorem n9011_0_0j7 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t7
private theorem n9011_0_0j8 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t8
private theorem n9011_0_0j9 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9011_0_0v (by simp) n9011_0_0t9
private theorem n9011_0_0j4 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9011_valid endpointValue9012_valid endpointPass9011_4
private theorem n9011_0_0j10 : SpanFeatureComponent (atomOwner ⟨9011,by decide⟩) 134 (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9011_valid endpointValue9012_valid endpointPass9011_10
theorem atomReplay9011 : Numerics.SpanFeatureBounds (atomOwner ⟨9011,by decide⟩) (atomSpan ⟨9011,by decide⟩) (atomLeft ⟨9011,by decide⟩) (atomRight ⟨9011,by decide⟩) := by
  have hs : atomSpan ⟨9011,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9011,by decide⟩ = (⟨3814223293,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9011,by decide⟩ = (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9011_0_0j0
  · exact n9011_0_0j1
  · exact n9011_0_0j2
  · exact n9011_0_0j3
  · exact n9011_0_0j4
  · exact n9011_0_0j5
  · exact n9011_0_0j6
  · exact n9011_0_0j7
  · exact n9011_0_0j8
  · exact n9011_0_0j9
  · exact n9011_0_0j10
private theorem n9012_0_0j0 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t0
private theorem n9012_0_0j1 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t1
private theorem n9012_0_0j2 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t2
private theorem n9012_0_0j3 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t3
private theorem n9012_0_0j5 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t5
private theorem n9012_0_0j6 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9012_0_0v (fun _ => activeSpan134) n9012_0_0t6
private theorem n9012_0_0j7 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t7
private theorem n9012_0_0j8 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t8
private theorem n9012_0_0j9 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9012_0_0v (by simp) n9012_0_0t9
private theorem n9012_0_0j4 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9012_valid endpointValue9013_valid endpointPass9012_4
private theorem n9012_0_0j10 : SpanFeatureComponent (atomOwner ⟨9012,by decide⟩) 134 (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) (⟨2207363,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9012_valid endpointValue9013_valid endpointPass9012_10
theorem atomReplay9012 : Numerics.SpanFeatureBounds (atomOwner ⟨9012,by decide⟩) (atomSpan ⟨9012,by decide⟩) (atomLeft ⟨9012,by decide⟩) (atomRight ⟨9012,by decide⟩) := by
  have hs : atomSpan ⟨9012,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9012,by decide⟩ = (⟨6102837317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9012,by decide⟩ = (⟨2207363,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9012_0_0j0
  · exact n9012_0_0j1
  · exact n9012_0_0j2
  · exact n9012_0_0j3
  · exact n9012_0_0j4
  · exact n9012_0_0j5
  · exact n9012_0_0j6
  · exact n9012_0_0j7
  · exact n9012_0_0j8
  · exact n9012_0_0j9
  · exact n9012_0_0j10
private theorem n9013_0_0j0 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t0
private theorem n9013_0_0j1 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t1
private theorem n9013_0_0j2 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t2
private theorem n9013_0_0j3 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t3
private theorem n9013_0_0j5 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t5
private theorem n9013_0_0j6 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9013_0_0v (fun _ => activeSpan134) n9013_0_0t6
private theorem n9013_0_0j7 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t7
private theorem n9013_0_0j8 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t8
private theorem n9013_0_0j9 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9013_0_0v (by simp) n9013_0_0t9
private theorem n9013_0_0j4 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9013_valid endpointValue9014_valid endpointPass9013_4
private theorem n9013_0_0j10 : SpanFeatureComponent (atomOwner ⟨9013,by decide⟩) 134 (⟨2207363,3276800,by decide,by decide⟩ : ℚ) (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9013_valid endpointValue9014_valid endpointPass9013_10
theorem atomReplay9013 : Numerics.SpanFeatureBounds (atomOwner ⟨9013,by decide⟩) (atomSpan ⟨9013,by decide⟩) (atomLeft ⟨9013,by decide⟩) (atomRight ⟨9013,by decide⟩) := by
  have hs : atomSpan ⟨9013,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9013,by decide⟩ = (⟨2207363,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9013,by decide⟩ = (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9013_0_0j0
  · exact n9013_0_0j1
  · exact n9013_0_0j2
  · exact n9013_0_0j3
  · exact n9013_0_0j4
  · exact n9013_0_0j5
  · exact n9013_0_0j6
  · exact n9013_0_0j7
  · exact n9013_0_0j8
  · exact n9013_0_0j9
  · exact n9013_0_0j10
private theorem n9014_0_0j0 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t0
private theorem n9014_0_0j1 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t1
private theorem n9014_0_0j2 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t2
private theorem n9014_0_0j3 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t3
private theorem n9014_0_0j5 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t5
private theorem n9014_0_0j6 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9014_0_0v (fun _ => activeSpan134) n9014_0_0t6
private theorem n9014_0_0j7 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t7
private theorem n9014_0_0j8 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t8
private theorem n9014_0_0j9 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9014_0_0v (by simp) n9014_0_0t9
private theorem n9014_0_0j4 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9014_valid endpointValue9015_valid endpointPass9014_4
private theorem n9014_0_0j10 : SpanFeatureComponent (atomOwner ⟨9014,by decide⟩) 134 (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) (⟨152576915,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9014_valid endpointValue9015_valid endpointPass9014_10
theorem atomReplay9014 : Numerics.SpanFeatureBounds (atomOwner ⟨9014,by decide⟩) (atomSpan ⟨9014,by decide⟩) (atomLeft ⟨9014,by decide⟩) (atomRight ⟨9014,by decide⟩) := by
  have hs : atomSpan ⟨9014,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9014,by decide⟩ = (⟨30514984919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9014,by decide⟩ = (⟨152576915,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9014_0_0j0
  · exact n9014_0_0j1
  · exact n9014_0_0j2
  · exact n9014_0_0j3
  · exact n9014_0_0j4
  · exact n9014_0_0j5
  · exact n9014_0_0j6
  · exact n9014_0_0j7
  · exact n9014_0_0j8
  · exact n9014_0_0j9
  · exact n9014_0_0j10
private theorem n9015_0_0j0 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t0
private theorem n9015_0_0j1 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t1
private theorem n9015_0_0j2 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t2
private theorem n9015_0_0j3 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t3
private theorem n9015_0_0j5 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t5
private theorem n9015_0_0j6 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9015_0_0v (fun _ => activeSpan134) n9015_0_0t6
private theorem n9015_0_0j7 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t7
private theorem n9015_0_0j8 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t8
private theorem n9015_0_0j9 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9015_0_0v (by simp) n9015_0_0t9
private theorem n9015_0_0j4 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9015_valid endpointValue9016_valid endpointPass9015_4
private theorem n9015_0_0j10 : SpanFeatureComponent (atomOwner ⟨9015,by decide⟩) 134 (⟨152576915,226492416,by decide,by decide⟩ : ℚ) (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9015_valid endpointValue9016_valid endpointPass9015_10
theorem atomReplay9015 : Numerics.SpanFeatureBounds (atomOwner ⟨9015,by decide⟩) (atomSpan ⟨9015,by decide⟩) (atomLeft ⟨9015,by decide⟩) (atomRight ⟨9015,by decide⟩) := by
  have hs : atomSpan ⟨9015,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9015,by decide⟩ = (⟨152576915,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9015,by decide⟩ = (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9015_0_0j0
  · exact n9015_0_0j1
  · exact n9015_0_0j2
  · exact n9015_0_0j3
  · exact n9015_0_0j4
  · exact n9015_0_0j5
  · exact n9015_0_0j6
  · exact n9015_0_0j7
  · exact n9015_0_0j8
  · exact n9015_0_0j9
  · exact n9015_0_0j10
private theorem n9016_0_0j0 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t0
private theorem n9016_0_0j1 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t1
private theorem n9016_0_0j2 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t2
private theorem n9016_0_0j3 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t3
private theorem n9016_0_0j5 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t5
private theorem n9016_0_0j6 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9016_0_0v (fun _ => activeSpan134) n9016_0_0t6
private theorem n9016_0_0j7 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t7
private theorem n9016_0_0j8 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t8
private theorem n9016_0_0j9 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9016_0_0v (by simp) n9016_0_0t9
private theorem n9016_0_0j4 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9016_valid endpointValue9017_valid endpointPass9016_4
private theorem n9016_0_0j10 : SpanFeatureComponent (atomOwner ⟨9016,by decide⟩) 134 (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) (⟨95363053,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9016_valid endpointValue9017_valid endpointPass9016_10
theorem atomReplay9016 : Numerics.SpanFeatureBounds (atomOwner ⟨9016,by decide⟩) (atomSpan ⟨9016,by decide⟩) (atomLeft ⟨9016,by decide⟩) (atomRight ⟨9016,by decide⟩) := by
  have hs : atomSpan ⟨9016,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9016,by decide⟩ = (⟨1130214087,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9016,by decide⟩ = (⟨95363053,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9016_0_0j0
  · exact n9016_0_0j1
  · exact n9016_0_0j2
  · exact n9016_0_0j3
  · exact n9016_0_0j4
  · exact n9016_0_0j5
  · exact n9016_0_0j6
  · exact n9016_0_0j7
  · exact n9016_0_0j8
  · exact n9016_0_0j9
  · exact n9016_0_0j10
private theorem n9017_0_0j0 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t0
private theorem n9017_0_0j1 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t1
private theorem n9017_0_0j2 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t2
private theorem n9017_0_0j3 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t3
private theorem n9017_0_0j5 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t5
private theorem n9017_0_0j6 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9017_0_0v (fun _ => activeSpan134) n9017_0_0t6
private theorem n9017_0_0j7 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t7
private theorem n9017_0_0j8 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t8
private theorem n9017_0_0j9 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9017_0_0v (by simp) n9017_0_0t9
private theorem n9017_0_0j4 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9017_valid endpointValue9018_valid endpointPass9017_4
private theorem n9017_0_0j10 : SpanFeatureComponent (atomOwner ⟨9017,by decide⟩) 134 (⟨95363053,141557760,by decide,by decide⟩ : ℚ) (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9017_valid endpointValue9018_valid endpointPass9017_10
theorem atomReplay9017 : Numerics.SpanFeatureBounds (atomOwner ⟨9017,by decide⟩) (atomSpan ⟨9017,by decide⟩) (atomLeft ⟨9017,by decide⟩) (atomRight ⟨9017,by decide⟩) := by
  have hs : atomSpan ⟨9017,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9017,by decide⟩ = (⟨95363053,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9017,by decide⟩ = (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9017_0_0j0
  · exact n9017_0_0j1
  · exact n9017_0_0j2
  · exact n9017_0_0j3
  · exact n9017_0_0j4
  · exact n9017_0_0j5
  · exact n9017_0_0j6
  · exact n9017_0_0j7
  · exact n9017_0_0j8
  · exact n9017_0_0j9
  · exact n9017_0_0j10
private theorem n9018_0_0j0 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t0
private theorem n9018_0_0j1 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t1
private theorem n9018_0_0j2 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t2
private theorem n9018_0_0j3 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t3
private theorem n9018_0_0j5 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t5
private theorem n9018_0_0j6 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9018_0_0v (fun _ => activeSpan134) n9018_0_0t6
private theorem n9018_0_0j7 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t7
private theorem n9018_0_0j8 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t8
private theorem n9018_0_0j9 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9018_0_0v (by simp) n9018_0_0t9
private theorem n9018_0_0j4 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9018_valid endpointValue9019_valid endpointPass9018_4
private theorem n9018_0_0j10 : SpanFeatureComponent (atomOwner ⟨9018,by decide⟩) 134 (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) (⟨141282259,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9018_valid endpointValue9019_valid endpointPass9018_10
theorem atomReplay9018 : Numerics.SpanFeatureBounds (atomOwner ⟨9018,by decide⟩) (atomSpan ⟨9018,by decide⟩) (atomLeft ⟨9018,by decide⟩) (atomRight ⟨9018,by decide⟩) := by
  have hs : atomSpan ⟨9018,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9018,by decide⟩ = (⟨30516572827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9018,by decide⟩ = (⟨141282259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9018_0_0j0
  · exact n9018_0_0j1
  · exact n9018_0_0j2
  · exact n9018_0_0j3
  · exact n9018_0_0j4
  · exact n9018_0_0j5
  · exact n9018_0_0j6
  · exact n9018_0_0j7
  · exact n9018_0_0j8
  · exact n9018_0_0j9
  · exact n9018_0_0j10
private theorem n9019_0_0j0 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t0
private theorem n9019_0_0j1 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t1
private theorem n9019_0_0j2 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t2
private theorem n9019_0_0j3 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t3
private theorem n9019_0_0j5 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t5
private theorem n9019_0_0j6 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9019_0_0v (fun _ => activeSpan134) n9019_0_0t6
private theorem n9019_0_0j7 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t7
private theorem n9019_0_0j8 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t8
private theorem n9019_0_0j9 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9019_0_0v (by simp) n9019_0_0t9
private theorem n9019_0_0j4 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9019_valid endpointValue9020_valid endpointPass9019_4
private theorem n9019_0_0j10 : SpanFeatureComponent (atomOwner ⟨9019,by decide⟩) 134 (⟨141282259,209715200,by decide,by decide⟩ : ℚ) (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9019_valid endpointValue9020_valid endpointPass9019_10
theorem atomReplay9019 : Numerics.SpanFeatureBounds (atomOwner ⟨9019,by decide⟩) (atomSpan ⟨9019,by decide⟩) (atomLeft ⟨9019,by decide⟩) (atomRight ⟨9019,by decide⟩) := by
  have hs : atomSpan ⟨9019,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9019,by decide⟩ = (⟨141282259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9019,by decide⟩ = (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9019_0_0j0
  · exact n9019_0_0j1
  · exact n9019_0_0j2
  · exact n9019_0_0j3
  · exact n9019_0_0j4
  · exact n9019_0_0j5
  · exact n9019_0_0j6
  · exact n9019_0_0j7
  · exact n9019_0_0j8
  · exact n9019_0_0j9
  · exact n9019_0_0j10
private theorem n9020_0_0j0 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t0
private theorem n9020_0_0j1 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t1
private theorem n9020_0_0j2 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t2
private theorem n9020_0_0j3 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t3
private theorem n9020_0_0j5 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t5
private theorem n9020_0_0j6 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9020_0_0v (fun _ => activeSpan134) n9020_0_0t6
private theorem n9020_0_0j7 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t7
private theorem n9020_0_0j8 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t8
private theorem n9020_0_0j9 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9020_0_0v (by simp) n9020_0_0t9
private theorem n9020_0_0j4 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9020_valid endpointValue9021_valid endpointPass9020_4
private theorem n9020_0_0j10 : SpanFeatureComponent (atomOwner ⟨9020,by decide⟩) 134 (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) (⟨1819,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9020_valid endpointValue9021_valid endpointPass9020_10
theorem atomReplay9020 : Numerics.SpanFeatureBounds (atomOwner ⟨9020,by decide⟩) (atomSpan ⟨9020,by decide⟩) (atomLeft ⟨9020,by decide⟩) (atomRight ⟨9020,by decide⟩) := by
  have hs : atomSpan ⟨9020,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9020,by decide⟩ = (⟨6103472461,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9020,by decide⟩ = (⟨1819,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9020_0_0j0
  · exact n9020_0_0j1
  · exact n9020_0_0j2
  · exact n9020_0_0j3
  · exact n9020_0_0j4
  · exact n9020_0_0j5
  · exact n9020_0_0j6
  · exact n9020_0_0j7
  · exact n9020_0_0j8
  · exact n9020_0_0j9
  · exact n9020_0_0j10
private theorem n9021_0_0j0 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t0
private theorem n9021_0_0j1 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t1
private theorem n9021_0_0j2 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t2
private theorem n9021_0_0j3 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t3
private theorem n9021_0_0j5 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t5
private theorem n9021_0_0j6 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9021_0_0v (fun _ => activeSpan134) n9021_0_0t6
private theorem n9021_0_0j7 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t7
private theorem n9021_0_0j8 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t8
private theorem n9021_0_0j9 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9021_0_0v (by simp) n9021_0_0t9
private theorem n9021_0_0j4 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9021_valid endpointValue9022_valid endpointPass9021_4
private theorem n9021_0_0j10 : SpanFeatureComponent (atomOwner ⟨9021,by decide⟩) 134 (⟨1819,2700,by decide,by decide⟩ : ℚ) (⟨226060361,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9021_valid endpointValue9022_valid endpointPass9021_10
theorem atomReplay9021 : Numerics.SpanFeatureBounds (atomOwner ⟨9021,by decide⟩) (atomSpan ⟨9021,by decide⟩) (atomLeft ⟨9021,by decide⟩) (atomRight ⟨9021,by decide⟩) := by
  have hs : atomSpan ⟨9021,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9021,by decide⟩ = (⟨1819,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9021,by decide⟩ = (⟨226060361,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9021_0_0j0
  · exact n9021_0_0j1
  · exact n9021_0_0j2
  · exact n9021_0_0j3
  · exact n9021_0_0j4
  · exact n9021_0_0j5
  · exact n9021_0_0j6
  · exact n9021_0_0j7
  · exact n9021_0_0j8
  · exact n9021_0_0j9
  · exact n9021_0_0j10
private theorem n9022_0_0j0 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t0
private theorem n9022_0_0j1 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t1
private theorem n9022_0_0j2 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t2
private theorem n9022_0_0j3 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t3
private theorem n9022_0_0j5 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t5
private theorem n9022_0_0j6 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9022_0_0v (fun _ => activeSpan134) n9022_0_0t6
private theorem n9022_0_0j7 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t7
private theorem n9022_0_0j8 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t8
private theorem n9022_0_0j9 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9022_0_0v (by simp) n9022_0_0t9
private theorem n9022_0_0j4 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9022_valid endpointValue9023_valid endpointPass9022_4
private theorem n9022_0_0j10 : SpanFeatureComponent (atomOwner ⟨9022,by decide⟩) 134 (⟨226060361,335544320,by decide,by decide⟩ : ℚ) (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9022_valid endpointValue9023_valid endpointPass9022_10
theorem atomReplay9022 : Numerics.SpanFeatureBounds (atomOwner ⟨9022,by decide⟩) (atomSpan ⟨9022,by decide⟩) (atomLeft ⟨9022,by decide⟩) (atomRight ⟨9022,by decide⟩) := by
  have hs : atomSpan ⟨9022,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9022,by decide⟩ = (⟨226060361,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9022,by decide⟩ = (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9022_0_0j0
  · exact n9022_0_0j1
  · exact n9022_0_0j2
  · exact n9022_0_0j3
  · exact n9022_0_0j4
  · exact n9022_0_0j5
  · exact n9022_0_0j6
  · exact n9022_0_0j7
  · exact n9022_0_0j8
  · exact n9022_0_0j9
  · exact n9022_0_0j10
private theorem n9023_0_0j0 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t0
private theorem n9023_0_0j1 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t1
private theorem n9023_0_0j2 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t2
private theorem n9023_0_0j3 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t3
private theorem n9023_0_0j5 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t5
private theorem n9023_0_0j6 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9023_0_0v (fun _ => activeSpan134) n9023_0_0t6
private theorem n9023_0_0j7 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t7
private theorem n9023_0_0j8 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t8
private theorem n9023_0_0j9 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9023_0_0v (by simp) n9023_0_0t9
private theorem n9023_0_0j4 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9023_valid endpointValue9024_valid endpointPass9023_4
private theorem n9023_0_0j10 : SpanFeatureComponent (atomOwner ⟨9023,by decide⟩) 134 (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9023_valid endpointValue9024_valid endpointPass9023_10
theorem atomReplay9023 : Numerics.SpanFeatureBounds (atomOwner ⟨9023,by decide⟩) (atomSpan ⟨9023,by decide⟩) (atomLeft ⟨9023,by decide⟩) (atomRight ⟨9023,by decide⟩) := by
  have hs : atomSpan ⟨9023,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9023,by decide⟩ = (⟨3814817599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9023,by decide⟩ = (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9023_0_0j0
  · exact n9023_0_0j1
  · exact n9023_0_0j2
  · exact n9023_0_0j3
  · exact n9023_0_0j4
  · exact n9023_0_0j5
  · exact n9023_0_0j6
  · exact n9023_0_0j7
  · exact n9023_0_0j8
  · exact n9023_0_0j9
  · exact n9023_0_0j10

theorem replayPart281 : CoversIndices AtomReplayed 8992 9024 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8992 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8992
  · intro h
    exact atomReplay8993
  · intro h
    exact atomReplay8994
  · intro h
    exact atomReplay8995
  · intro h
    exact atomReplay8996
  · intro h
    exact atomReplay8997
  · intro h
    exact atomReplay8998
  · intro h
    exact atomReplay8999
  · intro h
    exact atomReplay9000
  · intro h
    exact atomReplay9001
  · intro h
    exact atomReplay9002
  · intro h
    exact atomReplay9003
  · intro h
    exact atomReplay9004
  · intro h
    exact atomReplay9005
  · intro h
    exact atomReplay9006
  · intro h
    exact atomReplay9007
  · intro h
    exact atomReplay9008
  · intro h
    exact atomReplay9009
  · intro h
    exact atomReplay9010
  · intro h
    exact atomReplay9011
  · intro h
    exact atomReplay9012
  · intro h
    exact atomReplay9013
  · intro h
    exact atomReplay9014
  · intro h
    exact atomReplay9015
  · intro h
    exact atomReplay9016
  · intro h
    exact atomReplay9017
  · intro h
    exact atomReplay9018
  · intro h
    exact atomReplay9019
  · intro h
    exact atomReplay9020
  · intro h
    exact atomReplay9021
  · intro h
    exact atomReplay9022
  · intro h
    exact atomReplay9023
end Frankl.CertificateFeature
