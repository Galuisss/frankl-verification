import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part299
import Frankl.CertificateFeatureReplay.Part297
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9568_0_0j0 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t0
private theorem n9568_0_0j1 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t1
private theorem n9568_0_0j2 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t2
private theorem n9568_0_0j3 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t3
private theorem n9568_0_0j5 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t5
private theorem n9568_0_0j6 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9568_0_0v (fun _ => activeSpan135) n9568_0_0t6
private theorem n9568_0_0j7 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t7
private theorem n9568_0_0j8 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t8
private theorem n9568_0_0j9 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9568_0_0v (by simp) n9568_0_0t9
private theorem n9568_0_0j4 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9568_valid endpointValue9569_valid endpointPass9568_4
private theorem n9568_0_0j10 : SpanFeatureComponent (atomOwner ⟨9568,by decide⟩) 135 (⟨60087673,88473600,by decide,by decide⟩ : ℚ) (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9568_valid endpointValue9569_valid endpointPass9568_10
theorem atomReplay9568 : Numerics.SpanFeatureBounds (atomOwner ⟨9568,by decide⟩) (atomSpan ⟨9568,by decide⟩) (atomLeft ⟨9568,by decide⟩) (atomRight ⟨9568,by decide⟩) := by
  have hs : atomSpan ⟨9568,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9568,by decide⟩ = (⟨60087673,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9568,by decide⟩ = (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9568_0_0j0
  · exact n9568_0_0j1
  · exact n9568_0_0j2
  · exact n9568_0_0j3
  · exact n9568_0_0j4
  · exact n9568_0_0j5
  · exact n9568_0_0j6
  · exact n9568_0_0j7
  · exact n9568_0_0j8
  · exact n9568_0_0j9
  · exact n9568_0_0j10
private theorem n9569_0_0j0 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t0
private theorem n9569_0_0j1 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t1
private theorem n9569_0_0j2 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t2
private theorem n9569_0_0j3 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t3
private theorem n9569_0_0j5 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t5
private theorem n9569_0_0j6 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9569_0_0v (fun _ => activeSpan135) n9569_0_0t6
private theorem n9569_0_0j7 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t7
private theorem n9569_0_0j8 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t8
private theorem n9569_0_0j9 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9569_0_0v (by simp) n9569_0_0t9
private theorem n9569_0_0j4 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9569_valid endpointValue9570_valid endpointPass9569_4
private theorem n9569_0_0j10 : SpanFeatureComponent (atomOwner ⟨9569,by decide⟩) 135 (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) (⟨28486637,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9569_valid endpointValue9570_valid endpointPass9569_10
theorem atomReplay9569 : Numerics.SpanFeatureBounds (atomOwner ⟨9569,by decide⟩) (atomSpan ⟨9569,by decide⟩) (atomLeft ⟨9569,by decide⟩) (atomRight ⟨9569,by decide⟩) := by
  have hs : atomSpan ⟨9569,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9569,by decide⟩ = (⟨30765228823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9569,by decide⟩ = (⟨28486637,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9569_0_0j0
  · exact n9569_0_0j1
  · exact n9569_0_0j2
  · exact n9569_0_0j3
  · exact n9569_0_0j4
  · exact n9569_0_0j5
  · exact n9569_0_0j6
  · exact n9569_0_0j7
  · exact n9569_0_0j8
  · exact n9569_0_0j9
  · exact n9569_0_0j10
private theorem n9570_0_0j0 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t0
private theorem n9570_0_0j1 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t1
private theorem n9570_0_0j2 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t2
private theorem n9570_0_0j3 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t3
private theorem n9570_0_0j5 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t5
private theorem n9570_0_0j6 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9570_0_0v (fun _ => activeSpan135) n9570_0_0t6
private theorem n9570_0_0j7 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t7
private theorem n9570_0_0j8 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t8
private theorem n9570_0_0j9 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9570_0_0v (by simp) n9570_0_0t9
private theorem n9570_0_0j4 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9570_valid endpointValue9571_valid endpointPass9570_4
private theorem n9570_0_0j10 : SpanFeatureComponent (atomOwner ⟨9570,by decide⟩) 135 (⟨28486637,41943040,by decide,by decide⟩ : ℚ) (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9570_valid endpointValue9571_valid endpointPass9570_10
theorem atomReplay9570 : Numerics.SpanFeatureBounds (atomOwner ⟨9570,by decide⟩) (atomSpan ⟨9570,by decide⟩) (atomLeft ⟨9570,by decide⟩) (atomRight ⟨9570,by decide⟩) := by
  have hs : atomSpan ⟨9570,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9570,by decide⟩ = (⟨28486637,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9570,by decide⟩ = (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9570_0_0j0
  · exact n9570_0_0j1
  · exact n9570_0_0j2
  · exact n9570_0_0j3
  · exact n9570_0_0j4
  · exact n9570_0_0j5
  · exact n9570_0_0j6
  · exact n9570_0_0j7
  · exact n9570_0_0j8
  · exact n9570_0_0j9
  · exact n9570_0_0j10
private theorem n9571_0_0j0 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t0
private theorem n9571_0_0j1 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t1
private theorem n9571_0_0j2 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t2
private theorem n9571_0_0j3 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t3
private theorem n9571_0_0j5 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t5
private theorem n9571_0_0j6 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9571_0_0v (fun _ => activeSpan135) n9571_0_0t6
private theorem n9571_0_0j7 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t7
private theorem n9571_0_0j8 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t8
private theorem n9571_0_0j9 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9571_0_0v (by simp) n9571_0_0t9
private theorem n9571_0_0j4 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9571_valid endpointValue9572_valid endpointPass9571_4
private theorem n9571_0_0j10 : SpanFeatureComponent (atomOwner ⟨9571,by decide⟩) 135 (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) (⟨96144509,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9571_valid endpointValue9572_valid endpointPass9571_10
theorem atomReplay9571 : Numerics.SpanFeatureBounds (atomOwner ⟨9571,by decide⟩) (atomSpan ⟨9571,by decide⟩) (atomLeft ⟨9571,by decide⟩) (atomRight ⟨9571,by decide⟩) := by
  have hs : atomSpan ⟨9571,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9571,by decide⟩ = (⟨30765905981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9571,by decide⟩ = (⟨96144509,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9571_0_0j0
  · exact n9571_0_0j1
  · exact n9571_0_0j2
  · exact n9571_0_0j3
  · exact n9571_0_0j4
  · exact n9571_0_0j5
  · exact n9571_0_0j6
  · exact n9571_0_0j7
  · exact n9571_0_0j8
  · exact n9571_0_0j9
  · exact n9571_0_0j10
private theorem n9572_0_0j0 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t0
private theorem n9572_0_0j1 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t1
private theorem n9572_0_0j2 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t2
private theorem n9572_0_0j3 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t3
private theorem n9572_0_0j5 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t5
private theorem n9572_0_0j6 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9572_0_0v (fun _ => activeSpan135) n9572_0_0t6
private theorem n9572_0_0j7 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t7
private theorem n9572_0_0j8 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t8
private theorem n9572_0_0j9 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9572_0_0v (by simp) n9572_0_0t9
private theorem n9572_0_0j4 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9572_valid endpointValue9573_valid endpointPass9572_4
private theorem n9572_0_0j10 : SpanFeatureComponent (atomOwner ⟨9572,by decide⟩) 135 (⟨96144509,141557760,by decide,by decide⟩ : ℚ) (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9572_valid endpointValue9573_valid endpointPass9572_10
theorem atomReplay9572 : Numerics.SpanFeatureBounds (atomOwner ⟨9572,by decide⟩) (atomSpan ⟨9572,by decide⟩) (atomLeft ⟨9572,by decide⟩) (atomRight ⟨9572,by decide⟩) := by
  have hs : atomSpan ⟨9572,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9572,by decide⟩ = (⟨96144509,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9572,by decide⟩ = (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9572_0_0j0
  · exact n9572_0_0j1
  · exact n9572_0_0j2
  · exact n9572_0_0j3
  · exact n9572_0_0j4
  · exact n9572_0_0j5
  · exact n9572_0_0j6
  · exact n9572_0_0j7
  · exact n9572_0_0j8
  · exact n9572_0_0j9
  · exact n9572_0_0j10
private theorem n9573_0_0j0 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t0
private theorem n9573_0_0j1 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t1
private theorem n9573_0_0j2 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t2
private theorem n9573_0_0j3 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t3
private theorem n9573_0_0j5 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t5
private theorem n9573_0_0j6 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9573_0_0v (fun _ => activeSpan135) n9573_0_0t6
private theorem n9573_0_0j7 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t7
private theorem n9573_0_0j8 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t8
private theorem n9573_0_0j9 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9573_0_0v (by simp) n9573_0_0t9
private theorem n9573_0_0j4 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9573_valid endpointValue9574_valid endpointPass9573_4
private theorem n9573_0_0j10 : SpanFeatureComponent (atomOwner ⟨9573,by decide⟩) 135 (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9573_valid endpointValue9574_valid endpointPass9573_10
theorem atomReplay9573 : Numerics.SpanFeatureBounds (atomOwner ⟨9573,by decide⟩) (atomSpan ⟨9573,by decide⟩) (atomLeft ⟨9573,by decide⟩) (atomRight ⟨9573,by decide⟩) := by
  have hs : atomSpan ⟨9573,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9573,by decide⟩ = (⟨1139502913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9573,by decide⟩ = (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9573_0_0j0
  · exact n9573_0_0j1
  · exact n9573_0_0j2
  · exact n9573_0_0j3
  · exact n9573_0_0j4
  · exact n9573_0_0j5
  · exact n9573_0_0j6
  · exact n9573_0_0j7
  · exact n9573_0_0j8
  · exact n9573_0_0j9
  · exact n9573_0_0j10
private theorem n9574_0_0j0 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t0
private theorem n9574_0_0j1 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t1
private theorem n9574_0_0j2 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t2
private theorem n9574_0_0j3 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t3
private theorem n9574_0_0j5 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t5
private theorem n9574_0_0j6 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9574_0_0v (fun _ => activeSpan135) n9574_0_0t6
private theorem n9574_0_0j7 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t7
private theorem n9574_0_0j8 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t8
private theorem n9574_0_0j9 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9574_0_0v (by simp) n9574_0_0t9
private theorem n9574_0_0j4 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9574_valid endpointValue9575_valid endpointPass9574_4
private theorem n9574_0_0j10 : SpanFeatureComponent (atomOwner ⟨9574,by decide⟩) 135 (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9574_valid endpointValue9575_valid endpointPass9574_10
theorem atomReplay9574 : Numerics.SpanFeatureBounds (atomOwner ⟨9574,by decide⟩) (atomSpan ⟨9574,by decide⟩) (atomLeft ⟨9574,by decide⟩) (atomRight ⟨9574,by decide⟩) := by
  have hs : atomSpan ⟨9574,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9574,by decide⟩ = (⟨3845864161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9574,by decide⟩ = (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9574_0_0j0
  · exact n9574_0_0j1
  · exact n9574_0_0j2
  · exact n9574_0_0j3
  · exact n9574_0_0j4
  · exact n9574_0_0j5
  · exact n9574_0_0j6
  · exact n9574_0_0j7
  · exact n9574_0_0j8
  · exact n9574_0_0j9
  · exact n9574_0_0j10
private theorem n9575_0_0j0 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t0
private theorem n9575_0_0j1 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t1
private theorem n9575_0_0j2 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t2
private theorem n9575_0_0j3 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t3
private theorem n9575_0_0j5 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t5
private theorem n9575_0_0j6 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9575_0_0v (fun _ => activeSpan135) n9575_0_0t6
private theorem n9575_0_0j7 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t7
private theorem n9575_0_0j8 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t8
private theorem n9575_0_0j9 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9575_0_0v (by simp) n9575_0_0t9
private theorem n9575_0_0j4 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9575_valid endpointValue9576_valid endpointPass9575_4
private theorem n9575_0_0j10 : SpanFeatureComponent (atomOwner ⟨9575,by decide⟩) 135 (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) (⟨4347,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9575_valid endpointValue9576_valid endpointPass9575_10
theorem atomReplay9575 : Numerics.SpanFeatureBounds (atomOwner ⟨9575,by decide⟩) (atomSpan ⟨9575,by decide⟩) (atomLeft ⟨9575,by decide⟩) (atomRight ⟨9575,by decide⟩) := by
  have hs : atomSpan ⟨9575,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9575,by decide⟩ = (⟨6153449357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9575,by decide⟩ = (⟨4347,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9575_0_0j0
  · exact n9575_0_0j1
  · exact n9575_0_0j2
  · exact n9575_0_0j3
  · exact n9575_0_0j4
  · exact n9575_0_0j5
  · exact n9575_0_0j6
  · exact n9575_0_0j7
  · exact n9575_0_0j8
  · exact n9575_0_0j9
  · exact n9575_0_0j10
private theorem n9576_0_0j0 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t0
private theorem n9576_0_0j1 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t1
private theorem n9576_0_0j2 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t2
private theorem n9576_0_0j3 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t3
private theorem n9576_0_0j5 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t5
private theorem n9576_0_0j6 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9576_0_0v (fun _ => activeSpan135) n9576_0_0t6
private theorem n9576_0_0j7 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t7
private theorem n9576_0_0j8 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t8
private theorem n9576_0_0j9 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9576_0_0v (by simp) n9576_0_0t9
private theorem n9576_0_0j4 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9576_valid endpointValue9577_valid endpointPass9576_4
private theorem n9576_0_0j10 : SpanFeatureComponent (atomOwner ⟨9576,by decide⟩) 135 (⟨4347,6400,by decide,by decide⟩ : ℚ) (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9576_valid endpointValue9577_valid endpointPass9576_10
theorem atomReplay9576 : Numerics.SpanFeatureBounds (atomOwner ⟨9576,by decide⟩) (atomSpan ⟨9576,by decide⟩) (atomLeft ⟨9576,by decide⟩) (atomRight ⟨9576,by decide⟩) := by
  have hs : atomSpan ⟨9576,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9576,by decide⟩ = (⟨4347,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9576,by decide⟩ = (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9576_0_0j0
  · exact n9576_0_0j1
  · exact n9576_0_0j2
  · exact n9576_0_0j3
  · exact n9576_0_0j4
  · exact n9576_0_0j5
  · exact n9576_0_0j6
  · exact n9576_0_0j7
  · exact n9576_0_0j8
  · exact n9576_0_0j9
  · exact n9576_0_0j10
private theorem n9577_0_0j0 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t0
private theorem n9577_0_0j1 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t1
private theorem n9577_0_0j2 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t2
private theorem n9577_0_0j3 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t3
private theorem n9577_0_0j5 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t5
private theorem n9577_0_0j6 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9577_0_0v (fun _ => activeSpan135) n9577_0_0t6
private theorem n9577_0_0j7 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t7
private theorem n9577_0_0j8 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t8
private theorem n9577_0_0j9 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9577_0_0v (by simp) n9577_0_0t9
private theorem n9577_0_0j4 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9577_valid endpointValue9578_valid endpointPass9577_4
private theorem n9577_0_0j10 : SpanFeatureComponent (atomOwner ⟨9577,by decide⟩) 135 (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9577_valid endpointValue9578_valid endpointPass9577_10
theorem atomReplay9577 : Numerics.SpanFeatureBounds (atomOwner ⟨9577,by decide⟩) (atomSpan ⟨9577,by decide⟩) (atomLeft ⟨9577,by decide⟩) (atomRight ⟨9577,by decide⟩) := by
  have hs : atomSpan ⟨9577,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9577,by decide⟩ = (⟨6153582067,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9577,by decide⟩ = (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9577_0_0j0
  · exact n9577_0_0j1
  · exact n9577_0_0j2
  · exact n9577_0_0j3
  · exact n9577_0_0j4
  · exact n9577_0_0j5
  · exact n9577_0_0j6
  · exact n9577_0_0j7
  · exact n9577_0_0j8
  · exact n9577_0_0j9
  · exact n9577_0_0j10
private theorem n9578_0_0j0 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t0
private theorem n9578_0_0j1 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t1
private theorem n9578_0_0j2 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t2
private theorem n9578_0_0j3 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t3
private theorem n9578_0_0j5 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t5
private theorem n9578_0_0j6 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9578_0_0v (fun _ => activeSpan135) n9578_0_0t6
private theorem n9578_0_0j7 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t7
private theorem n9578_0_0j8 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t8
private theorem n9578_0_0j9 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9578_0_0v (by simp) n9578_0_0t9
private theorem n9578_0_0j4 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9578_valid endpointValue9579_valid endpointPass9578_4
private theorem n9578_0_0j10 : SpanFeatureComponent (atomOwner ⟨9578,by decide⟩) 135 (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9578_valid endpointValue9579_valid endpointPass9578_10
theorem atomReplay9578 : Numerics.SpanFeatureBounds (atomOwner ⟨9578,by decide⟩) (atomSpan ⟨9578,by decide⟩) (atomLeft ⟨9578,by decide⟩) (atomRight ⟨9578,by decide⟩) := by
  have hs : atomSpan ⟨9578,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9578,by decide⟩ = (⟨3846030047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9578,by decide⟩ = (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9578_0_0j0
  · exact n9578_0_0j1
  · exact n9578_0_0j2
  · exact n9578_0_0j3
  · exact n9578_0_0j4
  · exact n9578_0_0j5
  · exact n9578_0_0j6
  · exact n9578_0_0j7
  · exact n9578_0_0j8
  · exact n9578_0_0j9
  · exact n9578_0_0j10
private theorem n9579_0_0j0 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t0
private theorem n9579_0_0j1 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t1
private theorem n9579_0_0j2 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t2
private theorem n9579_0_0j3 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t3
private theorem n9579_0_0j5 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t5
private theorem n9579_0_0j6 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9579_0_0v (fun _ => activeSpan135) n9579_0_0t6
private theorem n9579_0_0j7 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t7
private theorem n9579_0_0j8 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t8
private theorem n9579_0_0j9 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9579_0_0v (by simp) n9579_0_0t9
private theorem n9579_0_0j4 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9579_valid endpointValue9580_valid endpointPass9579_4
private theorem n9579_0_0j10 : SpanFeatureComponent (atomOwner ⟨9579,by decide⟩) 135 (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) (⟨96152803,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9579_valid endpointValue9580_valid endpointPass9579_10
theorem atomReplay9579 : Numerics.SpanFeatureBounds (atomOwner ⟨9579,by decide⟩) (atomSpan ⟨9579,by decide⟩) (atomLeft ⟨9579,by decide⟩) (atomRight ⟨9579,by decide⟩) := by
  have hs : atomSpan ⟨9579,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9579,by decide⟩ = (⟨1139576639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9579,by decide⟩ = (⟨96152803,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9579_0_0j0
  · exact n9579_0_0j1
  · exact n9579_0_0j2
  · exact n9579_0_0j3
  · exact n9579_0_0j4
  · exact n9579_0_0j5
  · exact n9579_0_0j6
  · exact n9579_0_0j7
  · exact n9579_0_0j8
  · exact n9579_0_0j9
  · exact n9579_0_0j10
private theorem n9580_0_0j0 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t0
private theorem n9580_0_0j1 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t1
private theorem n9580_0_0j2 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t2
private theorem n9580_0_0j3 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t3
private theorem n9580_0_0j5 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t5
private theorem n9580_0_0j6 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9580_0_0v (fun _ => activeSpan135) n9580_0_0t6
private theorem n9580_0_0j7 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t7
private theorem n9580_0_0j8 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t8
private theorem n9580_0_0j9 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9580_0_0v (by simp) n9580_0_0t9
private theorem n9580_0_0j4 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9580_valid endpointValue9581_valid endpointPass9580_4
private theorem n9580_0_0j10 : SpanFeatureComponent (atomOwner ⟨9580,by decide⟩) 135 (⟨96152803,141557760,by decide,by decide⟩ : ℚ) (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9580_valid endpointValue9581_valid endpointPass9580_10
theorem atomReplay9580 : Numerics.SpanFeatureBounds (atomOwner ⟨9580,by decide⟩) (atomSpan ⟨9580,by decide⟩) (atomLeft ⟨9580,by decide⟩) (atomRight ⟨9580,by decide⟩) := by
  have hs : atomSpan ⟨9580,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9580,by decide⟩ = (⟨96152803,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9580,by decide⟩ = (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9580_0_0j0
  · exact n9580_0_0j1
  · exact n9580_0_0j2
  · exact n9580_0_0j3
  · exact n9580_0_0j4
  · exact n9580_0_0j5
  · exact n9580_0_0j6
  · exact n9580_0_0j7
  · exact n9580_0_0j8
  · exact n9580_0_0j9
  · exact n9580_0_0j10
private theorem n9581_0_0j0 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t0
private theorem n9581_0_0j1 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t1
private theorem n9581_0_0j2 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t2
private theorem n9581_0_0j3 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t3
private theorem n9581_0_0j5 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t5
private theorem n9581_0_0j6 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9581_0_0v (fun _ => activeSpan135) n9581_0_0t6
private theorem n9581_0_0j7 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t7
private theorem n9581_0_0j8 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t8
private theorem n9581_0_0j9 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9581_0_0v (by simp) n9581_0_0t9
private theorem n9581_0_0j4 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9581_valid endpointValue9582_valid endpointPass9581_4
private theorem n9581_0_0j10 : SpanFeatureComponent (atomOwner ⟨9581,by decide⟩) 135 (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) (⟨28490323,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9581_valid endpointValue9582_valid endpointPass9581_10
theorem atomReplay9581 : Numerics.SpanFeatureBounds (atomOwner ⟨9581,by decide⟩) (atomSpan ⟨9581,by decide⟩) (atomLeft ⟨9581,by decide⟩) (atomRight ⟨9581,by decide⟩) := by
  have hs : atomSpan ⟨9581,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9581,by decide⟩ = (⟨30769223491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9581,by decide⟩ = (⟨28490323,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9581_0_0j0
  · exact n9581_0_0j1
  · exact n9581_0_0j2
  · exact n9581_0_0j3
  · exact n9581_0_0j4
  · exact n9581_0_0j5
  · exact n9581_0_0j6
  · exact n9581_0_0j7
  · exact n9581_0_0j8
  · exact n9581_0_0j9
  · exact n9581_0_0j10
private theorem n9582_0_0j0 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t0
private theorem n9582_0_0j1 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t1
private theorem n9582_0_0j2 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t2
private theorem n9582_0_0j3 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t3
private theorem n9582_0_0j5 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t5
private theorem n9582_0_0j6 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9582_0_0v (fun _ => activeSpan135) n9582_0_0t6
private theorem n9582_0_0j7 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t7
private theorem n9582_0_0j8 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t8
private theorem n9582_0_0j9 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9582_0_0v (by simp) n9582_0_0t9
private theorem n9582_0_0j4 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9582_valid endpointValue9583_valid endpointPass9582_4
private theorem n9582_0_0j10 : SpanFeatureComponent (atomOwner ⟨9582,by decide⟩) 135 (⟨28490323,41943040,by decide,by decide⟩ : ℚ) (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9582_valid endpointValue9583_valid endpointPass9582_10
theorem atomReplay9582 : Numerics.SpanFeatureBounds (atomOwner ⟨9582,by decide⟩) (atomSpan ⟨9582,by decide⟩) (atomLeft ⟨9582,by decide⟩) (atomRight ⟨9582,by decide⟩) := by
  have hs : atomSpan ⟨9582,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9582,by decide⟩ = (⟨28490323,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9582,by decide⟩ = (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9582_0_0j0
  · exact n9582_0_0j1
  · exact n9582_0_0j2
  · exact n9582_0_0j3
  · exact n9582_0_0j4
  · exact n9582_0_0j5
  · exact n9582_0_0j6
  · exact n9582_0_0j7
  · exact n9582_0_0j8
  · exact n9582_0_0j9
  · exact n9582_0_0j10
private theorem n9583_0_0j0 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t0
private theorem n9583_0_0j1 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t1
private theorem n9583_0_0j2 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t2
private theorem n9583_0_0j3 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t3
private theorem n9583_0_0j5 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t5
private theorem n9583_0_0j6 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9583_0_0v (fun _ => activeSpan135) n9583_0_0t6
private theorem n9583_0_0j7 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t7
private theorem n9583_0_0j8 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t8
private theorem n9583_0_0j9 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9583_0_0v (by simp) n9583_0_0t9
private theorem n9583_0_0j4 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9583_valid endpointValue9584_valid endpointPass9583_4
private theorem n9583_0_0j10 : SpanFeatureComponent (atomOwner ⟨9583,by decide⟩) 135 (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) (⟨60098039,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9583_valid endpointValue9584_valid endpointPass9583_10
theorem atomReplay9583 : Numerics.SpanFeatureBounds (atomOwner ⟨9583,by decide⟩) (atomSpan ⟨9583,by decide⟩) (atomLeft ⟨9583,by decide⟩) (atomRight ⟨9583,by decide⟩) := by
  have hs : atomSpan ⟨9583,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9583,by decide⟩ = (⟨30769873001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9583,by decide⟩ = (⟨60098039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9583_0_0j0
  · exact n9583_0_0j1
  · exact n9583_0_0j2
  · exact n9583_0_0j3
  · exact n9583_0_0j4
  · exact n9583_0_0j5
  · exact n9583_0_0j6
  · exact n9583_0_0j7
  · exact n9583_0_0j8
  · exact n9583_0_0j9
  · exact n9583_0_0j10
private theorem n9584_0_0j0 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t0
private theorem n9584_0_0j1 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t1
private theorem n9584_0_0j2 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t2
private theorem n9584_0_0j3 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t3
private theorem n9584_0_0j5 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t5
private theorem n9584_0_0j6 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9584_0_0v (fun _ => activeSpan135) n9584_0_0t6
private theorem n9584_0_0j7 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t7
private theorem n9584_0_0j8 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t8
private theorem n9584_0_0j9 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9584_0_0v (by simp) n9584_0_0t9
private theorem n9584_0_0j4 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9584_valid endpointValue9585_valid endpointPass9584_4
private theorem n9584_0_0j10 : SpanFeatureComponent (atomOwner ⟨9584,by decide⟩) 135 (⟨60098039,88473600,by decide,by decide⟩ : ℚ) (⟨227929761,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9584_valid endpointValue9585_valid endpointPass9584_10
theorem atomReplay9584 : Numerics.SpanFeatureBounds (atomOwner ⟨9584,by decide⟩) (atomSpan ⟨9584,by decide⟩) (atomLeft ⟨9584,by decide⟩) (atomRight ⟨9584,by decide⟩) := by
  have hs : atomSpan ⟨9584,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9584,by decide⟩ = (⟨60098039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9584,by decide⟩ = (⟨227929761,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9584_0_0j0
  · exact n9584_0_0j1
  · exact n9584_0_0j2
  · exact n9584_0_0j3
  · exact n9584_0_0j4
  · exact n9584_0_0j5
  · exact n9584_0_0j6
  · exact n9584_0_0j7
  · exact n9584_0_0j8
  · exact n9584_0_0j9
  · exact n9584_0_0j10
private theorem n9585_0_0j0 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t0
private theorem n9585_0_0j1 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t1
private theorem n9585_0_0j2 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t2
private theorem n9585_0_0j3 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t3
private theorem n9585_0_0j5 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t5
private theorem n9585_0_0j6 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9585_0_0v (fun _ => activeSpan135) n9585_0_0t6
private theorem n9585_0_0j7 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t7
private theorem n9585_0_0j8 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t8
private theorem n9585_0_0j9 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9585_0_0v (by simp) n9585_0_0t9
private theorem n9585_0_0j4 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9585_valid endpointValue9586_valid endpointPass9585_4
private theorem n9585_0_0j10 : SpanFeatureComponent (atomOwner ⟨9585,by decide⟩) 135 (⟨227929761,335544320,by decide,by decide⟩ : ℚ) (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9585_valid endpointValue9586_valid endpointPass9585_10
theorem atomReplay9585 : Numerics.SpanFeatureBounds (atomOwner ⟨9585,by decide⟩) (atomSpan ⟨9585,by decide⟩) (atomLeft ⟨9585,by decide⟩) (atomRight ⟨9585,by decide⟩) := by
  have hs : atomSpan ⟨9585,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9585,by decide⟩ = (⟨227929761,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9585,by decide⟩ = (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9585_0_0j0
  · exact n9585_0_0j1
  · exact n9585_0_0j2
  · exact n9585_0_0j3
  · exact n9585_0_0j4
  · exact n9585_0_0j5
  · exact n9585_0_0j6
  · exact n9585_0_0j7
  · exact n9585_0_0j8
  · exact n9585_0_0j9
  · exact n9585_0_0j10
private theorem n9586_0_0j0 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t0
private theorem n9586_0_0j1 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t1
private theorem n9586_0_0j2 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t2
private theorem n9586_0_0j3 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t3
private theorem n9586_0_0j5 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t5
private theorem n9586_0_0j6 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9586_0_0v (fun _ => activeSpan135) n9586_0_0t6
private theorem n9586_0_0j7 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t7
private theorem n9586_0_0j8 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t8
private theorem n9586_0_0j9 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9586_0_0v (by simp) n9586_0_0t9
private theorem n9586_0_0j4 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9586_valid endpointValue9587_valid endpointPass9586_4
private theorem n9586_0_0j10 : SpanFeatureComponent (atomOwner ⟨9586,by decide⟩) 135 (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9586_valid endpointValue9587_valid endpointPass9586_10
theorem atomReplay9586 : Numerics.SpanFeatureBounds (atomOwner ⟨9586,by decide⟩) (atomSpan ⟨9586,by decide⟩) (atomLeft ⟨9586,by decide⟩) (atomRight ⟨9586,by decide⟩) := by
  have hs : atomSpan ⟨9586,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9586,by decide⟩ = (⟨3846354787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9586,by decide⟩ = (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9586_0_0j0
  · exact n9586_0_0j1
  · exact n9586_0_0j2
  · exact n9586_0_0j3
  · exact n9586_0_0j4
  · exact n9586_0_0j5
  · exact n9586_0_0j6
  · exact n9586_0_0j7
  · exact n9586_0_0j8
  · exact n9586_0_0j9
  · exact n9586_0_0j10
private theorem n9587_0_0j0 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t0
private theorem n9587_0_0j1 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t1
private theorem n9587_0_0j2 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t2
private theorem n9587_0_0j3 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t3
private theorem n9587_0_0j5 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t5
private theorem n9587_0_0j6 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9587_0_0v (fun _ => activeSpan135) n9587_0_0t6
private theorem n9587_0_0j7 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t7
private theorem n9587_0_0j8 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t8
private theorem n9587_0_0j9 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9587_0_0v (by simp) n9587_0_0t9
private theorem n9587_0_0j4 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9587_valid endpointValue9588_valid endpointPass9587_4
private theorem n9587_0_0j10 : SpanFeatureComponent (atomOwner ⟨9587,by decide⟩) 135 (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) (⟨17807567,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9587_valid endpointValue9588_valid endpointPass9587_10
theorem atomReplay9587 : Numerics.SpanFeatureBounds (atomOwner ⟨9587,by decide⟩) (atomSpan ⟨9587,by decide⟩) (atomLeft ⟨9587,by decide⟩) (atomRight ⟨9587,by decide⟩) := by
  have hs : atomSpan ⟨9587,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9587,by decide⟩ = (⟨6154231529,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9587,by decide⟩ = (⟨17807567,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9587_0_0j0
  · exact n9587_0_0j1
  · exact n9587_0_0j2
  · exact n9587_0_0j3
  · exact n9587_0_0j4
  · exact n9587_0_0j5
  · exact n9587_0_0j6
  · exact n9587_0_0j7
  · exact n9587_0_0j8
  · exact n9587_0_0j9
  · exact n9587_0_0j10
private theorem n9588_0_0j0 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t0
private theorem n9588_0_0j1 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t1
private theorem n9588_0_0j2 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t2
private theorem n9588_0_0j3 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t3
private theorem n9588_0_0j5 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t5
private theorem n9588_0_0j6 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9588_0_0v (fun _ => activeSpan135) n9588_0_0t6
private theorem n9588_0_0j7 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t7
private theorem n9588_0_0j8 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t8
private theorem n9588_0_0j9 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9588_0_0v (by simp) n9588_0_0t9
private theorem n9588_0_0j4 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9588_valid endpointValue9589_valid endpointPass9588_4
private theorem n9588_0_0j10 : SpanFeatureComponent (atomOwner ⟨9588,by decide⟩) 135 (⟨17807567,26214400,by decide,by decide⟩ : ℚ) (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9588_valid endpointValue9589_valid endpointPass9588_10
theorem atomReplay9588 : Numerics.SpanFeatureBounds (atomOwner ⟨9588,by decide⟩) (atomSpan ⟨9588,by decide⟩) (atomLeft ⟨9588,by decide⟩) (atomRight ⟨9588,by decide⟩) := by
  have hs : atomSpan ⟨9588,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9588,by decide⟩ = (⟨17807567,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9588,by decide⟩ = (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9588_0_0j0
  · exact n9588_0_0j1
  · exact n9588_0_0j2
  · exact n9588_0_0j3
  · exact n9588_0_0j4
  · exact n9588_0_0j5
  · exact n9588_0_0j6
  · exact n9588_0_0j7
  · exact n9588_0_0j8
  · exact n9588_0_0j9
  · exact n9588_0_0j10
private theorem n9589_0_0j0 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t0
private theorem n9589_0_0j1 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t1
private theorem n9589_0_0j2 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t2
private theorem n9589_0_0j3 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t3
private theorem n9589_0_0j5 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t5
private theorem n9589_0_0j6 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9589_0_0v (fun _ => activeSpan135) n9589_0_0t6
private theorem n9589_0_0j7 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t7
private theorem n9589_0_0j8 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t8
private theorem n9589_0_0j9 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9589_0_0v (by simp) n9589_0_0t9
private theorem n9589_0_0j4 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9589_valid endpointValue9590_valid endpointPass9589_4
private theorem n9589_0_0j10 : SpanFeatureComponent (atomOwner ⟨9589,by decide⟩) 135 (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9589_valid endpointValue9590_valid endpointPass9589_10
theorem atomReplay9589 : Numerics.SpanFeatureBounds (atomOwner ⟨9589,by decide⟩) (atomSpan ⟨9589,by decide⟩) (atomLeft ⟨9589,by decide⟩) (atomRight ⟨9589,by decide⟩) := by
  have hs : atomSpan ⟨9589,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9589,by decide⟩ = (⟨30771792683,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9589,by decide⟩ = (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9589_0_0j0
  · exact n9589_0_0j1
  · exact n9589_0_0j2
  · exact n9589_0_0j3
  · exact n9589_0_0j4
  · exact n9589_0_0j5
  · exact n9589_0_0j6
  · exact n9589_0_0j7
  · exact n9589_0_0j8
  · exact n9589_0_0j9
  · exact n9589_0_0j10
private theorem n9590_0_0j0 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t0
private theorem n9590_0_0j1 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t1
private theorem n9590_0_0j2 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t2
private theorem n9590_0_0j3 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t3
private theorem n9590_0_0j5 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t5
private theorem n9590_0_0j6 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9590_0_0v (fun _ => activeSpan135) n9590_0_0t6
private theorem n9590_0_0j7 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t7
private theorem n9590_0_0j8 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t8
private theorem n9590_0_0j9 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9590_0_0v (by simp) n9590_0_0t9
private theorem n9590_0_0j4 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9590_valid endpointValue9591_valid endpointPass9590_4
private theorem n9590_0_0j10 : SpanFeatureComponent (atomOwner ⟨9590,by decide⟩) 135 (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9590_valid endpointValue9591_valid endpointPass9590_10
theorem atomReplay9590 : Numerics.SpanFeatureBounds (atomOwner ⟨9590,by decide⟩) (atomSpan ⟨9590,by decide⟩) (atomLeft ⟨9590,by decide⟩) (atomRight ⟨9590,by decide⟩) := by
  have hs : atomSpan ⟨9590,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9590,by decide⟩ = (⟨769302709,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9590,by decide⟩ = (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9590_0_0j0
  · exact n9590_0_0j1
  · exact n9590_0_0j2
  · exact n9590_0_0j3
  · exact n9590_0_0j4
  · exact n9590_0_0j5
  · exact n9590_0_0j6
  · exact n9590_0_0j7
  · exact n9590_0_0j8
  · exact n9590_0_0j9
  · exact n9590_0_0j10
private theorem n9591_0_0j0 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t0
private theorem n9591_0_0j1 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t1
private theorem n9591_0_0j2 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t2
private theorem n9591_0_0j3 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t3
private theorem n9591_0_0j5 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t5
private theorem n9591_0_0j6 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9591_0_0v (fun _ => activeSpan135) n9591_0_0t6
private theorem n9591_0_0j7 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t7
private theorem n9591_0_0j8 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t8
private theorem n9591_0_0j9 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9591_0_0v (by simp) n9591_0_0t9
private theorem n9591_0_0j4 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9591_valid endpointValue9592_valid endpointPass9591_4
private theorem n9591_0_0j10 : SpanFeatureComponent (atomOwner ⟨9591,by decide⟩) 135 (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) (⟨300515,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9591_valid endpointValue9592_valid endpointPass9591_10
theorem atomReplay9591 : Numerics.SpanFeatureBounds (atomOwner ⟨9591,by decide⟩) (atomSpan ⟨9591,by decide⟩) (atomLeft ⟨9591,by decide⟩) (atomRight ⟨9591,by decide⟩) := by
  have hs : atomSpan ⟨9591,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9591,by decide⟩ = (⟨1139719363,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9591,by decide⟩ = (⟨300515,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9591_0_0j0
  · exact n9591_0_0j1
  · exact n9591_0_0j2
  · exact n9591_0_0j3
  · exact n9591_0_0j4
  · exact n9591_0_0j5
  · exact n9591_0_0j6
  · exact n9591_0_0j7
  · exact n9591_0_0j8
  · exact n9591_0_0j9
  · exact n9591_0_0j10
private theorem n9592_0_0j0 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t0
private theorem n9592_0_0j1 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t1
private theorem n9592_0_0j2 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t2
private theorem n9592_0_0j3 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t3
private theorem n9592_0_0j5 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t5
private theorem n9592_0_0j6 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9592_0_0v (fun _ => activeSpan135) n9592_0_0t6
private theorem n9592_0_0j7 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t7
private theorem n9592_0_0j8 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t8
private theorem n9592_0_0j9 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9592_0_0v (by simp) n9592_0_0t9
private theorem n9592_0_0j4 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9592_valid endpointValue9593_valid endpointPass9592_4
private theorem n9592_0_0j10 : SpanFeatureComponent (atomOwner ⟨9592,by decide⟩) 135 (⟨300515,442368,by decide,by decide⟩ : ℚ) (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9592_valid endpointValue9593_valid endpointPass9592_10
theorem atomReplay9592 : Numerics.SpanFeatureBounds (atomOwner ⟨9592,by decide⟩) (atomSpan ⟨9592,by decide⟩) (atomLeft ⟨9592,by decide⟩) (atomRight ⟨9592,by decide⟩) := by
  have hs : atomSpan ⟨9592,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9592,by decide⟩ = (⟨300515,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9592,by decide⟩ = (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9592_0_0j0
  · exact n9592_0_0j1
  · exact n9592_0_0j2
  · exact n9592_0_0j3
  · exact n9592_0_0j4
  · exact n9592_0_0j5
  · exact n9592_0_0j6
  · exact n9592_0_0j7
  · exact n9592_0_0j8
  · exact n9592_0_0j9
  · exact n9592_0_0j10
private theorem n9593_0_0j0 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t0
private theorem n9593_0_0j1 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t1
private theorem n9593_0_0j2 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t2
private theorem n9593_0_0j3 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t3
private theorem n9593_0_0j5 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t5
private theorem n9593_0_0j6 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9593_0_0v (fun _ => activeSpan135) n9593_0_0t6
private theorem n9593_0_0j7 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t7
private theorem n9593_0_0j8 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t8
private theorem n9593_0_0j9 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9593_0_0v (by simp) n9593_0_0t9
private theorem n9593_0_0j4 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9593_valid endpointValue9594_valid endpointPass9593_4
private theorem n9593_0_0j10 : SpanFeatureComponent (atomOwner ⟨9593,by decide⟩) 135 (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) (⟨142469253,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9593_valid endpointValue9594_valid endpointPass9593_10
theorem atomReplay9593 : Numerics.SpanFeatureBounds (atomOwner ⟨9593,by decide⟩) (atomSpan ⟨9593,by decide⟩) (atomLeft ⟨9593,by decide⟩) (atomRight ⟨9593,by decide⟩) := by
  have hs : atomSpan ⟨9593,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9593,by decide⟩ = (⟨30773047951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9593,by decide⟩ = (⟨142469253,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9593_0_0j0
  · exact n9593_0_0j1
  · exact n9593_0_0j2
  · exact n9593_0_0j3
  · exact n9593_0_0j4
  · exact n9593_0_0j5
  · exact n9593_0_0j6
  · exact n9593_0_0j7
  · exact n9593_0_0j8
  · exact n9593_0_0j9
  · exact n9593_0_0j10
private theorem n9594_0_0j0 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t0
private theorem n9594_0_0j1 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t1
private theorem n9594_0_0j2 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t2
private theorem n9594_0_0j3 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t3
private theorem n9594_0_0j5 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t5
private theorem n9594_0_0j6 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9594_0_0v (fun _ => activeSpan135) n9594_0_0t6
private theorem n9594_0_0j7 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t7
private theorem n9594_0_0j8 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t8
private theorem n9594_0_0j9 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9594_0_0v (by simp) n9594_0_0t9
private theorem n9594_0_0j4 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9594_valid endpointValue9595_valid endpointPass9594_4
private theorem n9594_0_0j10 : SpanFeatureComponent (atomOwner ⟨9594,by decide⟩) 135 (⟨142469253,209715200,by decide,by decide⟩ : ℚ) (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9594_valid endpointValue9595_valid endpointPass9594_10
theorem atomReplay9594 : Numerics.SpanFeatureBounds (atomOwner ⟨9594,by decide⟩) (atomSpan ⟨9594,by decide⟩) (atomLeft ⟨9594,by decide⟩) (atomRight ⟨9594,by decide⟩) := by
  have hs : atomSpan ⟨9594,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9594,by decide⟩ = (⟨142469253,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9594,by decide⟩ = (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9594_0_0j0
  · exact n9594_0_0j1
  · exact n9594_0_0j2
  · exact n9594_0_0j3
  · exact n9594_0_0j4
  · exact n9594_0_0j5
  · exact n9594_0_0j6
  · exact n9594_0_0j7
  · exact n9594_0_0j8
  · exact n9594_0_0j9
  · exact n9594_0_0j10
private theorem n9595_0_0j0 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t0
private theorem n9595_0_0j1 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t1
private theorem n9595_0_0j2 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t2
private theorem n9595_0_0j3 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t3
private theorem n9595_0_0j5 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t5
private theorem n9595_0_0j6 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9595_0_0v (fun _ => activeSpan135) n9595_0_0t6
private theorem n9595_0_0j7 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t7
private theorem n9595_0_0j8 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t8
private theorem n9595_0_0j9 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9595_0_0v (by simp) n9595_0_0t9
private theorem n9595_0_0j4 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9595_valid endpointValue9596_valid endpointPass9595_4
private theorem n9595_0_0j10 : SpanFeatureComponent (atomOwner ⟨9595,by decide⟩) 135 (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) (⟨480843379,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9595_valid endpointValue9596_valid endpointPass9595_10
theorem atomReplay9595 : Numerics.SpanFeatureBounds (atomOwner ⟨9595,by decide⟩) (atomSpan ⟨9595,by decide⟩) (atomLeft ⟨9595,by decide⟩) (atomRight ⟨9595,by decide⟩) := by
  have hs : atomSpan ⟨9595,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9595,by decide⟩ = (⟨6154733617,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9595,by decide⟩ = (⟨480843379,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9595_0_0j0
  · exact n9595_0_0j1
  · exact n9595_0_0j2
  · exact n9595_0_0j3
  · exact n9595_0_0j4
  · exact n9595_0_0j5
  · exact n9595_0_0j6
  · exact n9595_0_0j7
  · exact n9595_0_0j8
  · exact n9595_0_0j9
  · exact n9595_0_0j10
private theorem n9596_0_0j0 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t0
private theorem n9596_0_0j1 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t1
private theorem n9596_0_0j2 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t2
private theorem n9596_0_0j3 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t3
private theorem n9596_0_0j5 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t5
private theorem n9596_0_0j6 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9596_0_0v (fun _ => activeSpan135) n9596_0_0t6
private theorem n9596_0_0j7 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t7
private theorem n9596_0_0j8 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t8
private theorem n9596_0_0j9 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9596_0_0v (by simp) n9596_0_0t9
private theorem n9596_0_0j4 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9596_valid endpointValue9597_valid endpointPass9596_4
private theorem n9596_0_0j10 : SpanFeatureComponent (atomOwner ⟨9596,by decide⟩) 135 (⟨480843379,707788800,by decide,by decide⟩ : ℚ) (⟨227957653,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9596_valid endpointValue9597_valid endpointPass9596_10
theorem atomReplay9596 : Numerics.SpanFeatureBounds (atomOwner ⟨9596,by decide⟩) (atomSpan ⟨9596,by decide⟩) (atomLeft ⟨9596,by decide⟩) (atomRight ⟨9596,by decide⟩) := by
  have hs : atomSpan ⟨9596,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9596,by decide⟩ = (⟨480843379,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9596,by decide⟩ = (⟨227957653,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9596_0_0j0
  · exact n9596_0_0j1
  · exact n9596_0_0j2
  · exact n9596_0_0j3
  · exact n9596_0_0j4
  · exact n9596_0_0j5
  · exact n9596_0_0j6
  · exact n9596_0_0j7
  · exact n9596_0_0j8
  · exact n9596_0_0j9
  · exact n9596_0_0j10
private theorem n9597_0_0j0 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t0
private theorem n9597_0_0j1 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t1
private theorem n9597_0_0j2 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t2
private theorem n9597_0_0j3 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t3
private theorem n9597_0_0j5 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t5
private theorem n9597_0_0j6 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9597_0_0v (fun _ => activeSpan135) n9597_0_0t6
private theorem n9597_0_0j7 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t7
private theorem n9597_0_0j8 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t8
private theorem n9597_0_0j9 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9597_0_0v (by simp) n9597_0_0t9
private theorem n9597_0_0j4 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9597_valid endpointValue9598_valid endpointPass9597_4
private theorem n9597_0_0j10 : SpanFeatureComponent (atomOwner ⟨9597,by decide⟩) 135 (⟨227957653,335544320,by decide,by decide⟩ : ℚ) (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9597_valid endpointValue9598_valid endpointPass9597_10
theorem atomReplay9597 : Numerics.SpanFeatureBounds (atomOwner ⟨9597,by decide⟩) (atomSpan ⟨9597,by decide⟩) (atomLeft ⟨9597,by decide⟩) (atomRight ⟨9597,by decide⟩) := by
  have hs : atomSpan ⟨9597,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9597,by decide⟩ = (⟨227957653,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9597,by decide⟩ = (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9597_0_0j0
  · exact n9597_0_0j1
  · exact n9597_0_0j2
  · exact n9597_0_0j3
  · exact n9597_0_0j4
  · exact n9597_0_0j5
  · exact n9597_0_0j6
  · exact n9597_0_0j7
  · exact n9597_0_0j8
  · exact n9597_0_0j9
  · exact n9597_0_0j10
private theorem n9598_0_0j0 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t0
private theorem n9598_0_0j1 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t1
private theorem n9598_0_0j2 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t2
private theorem n9598_0_0j3 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t3
private theorem n9598_0_0j5 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t5
private theorem n9598_0_0j6 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9598_0_0v (fun _ => activeSpan135) n9598_0_0t6
private theorem n9598_0_0j7 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t7
private theorem n9598_0_0j8 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t8
private theorem n9598_0_0j9 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9598_0_0v (by simp) n9598_0_0t9
private theorem n9598_0_0j4 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9598_valid endpointValue9599_valid endpointPass9598_4
private theorem n9598_0_0j10 : SpanFeatureComponent (atomOwner ⟨9598,by decide⟩) 135 (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9598_valid endpointValue9599_valid endpointPass9598_10
theorem atomReplay9598 : Numerics.SpanFeatureBounds (atomOwner ⟨9598,by decide⟩) (atomSpan ⟨9598,by decide⟩) (atomLeft ⟨9598,by decide⟩) (atomRight ⟨9598,by decide⟩) := by
  have hs : atomSpan ⟨9598,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9598,by decide⟩ = (⟨3846823597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9598,by decide⟩ = (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9598_0_0j0
  · exact n9598_0_0j1
  · exact n9598_0_0j2
  · exact n9598_0_0j3
  · exact n9598_0_0j4
  · exact n9598_0_0j5
  · exact n9598_0_0j6
  · exact n9598_0_0j7
  · exact n9598_0_0j8
  · exact n9598_0_0j9
  · exact n9598_0_0j10
private theorem n9599_0_0j0 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t0
private theorem n9599_0_0j1 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t1
private theorem n9599_0_0j2 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t2
private theorem n9599_0_0j3 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t3
private theorem n9599_0_0j5 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t5
private theorem n9599_0_0j6 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9599_0_0v (fun _ => activeSpan135) n9599_0_0t6
private theorem n9599_0_0j7 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t7
private theorem n9599_0_0j8 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t8
private theorem n9599_0_0j9 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9599_0_0v (by simp) n9599_0_0t9
private theorem n9599_0_0j4 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9599_valid endpointValue9600_valid endpointPass9599_4
private theorem n9599_0_0j10 : SpanFeatureComponent (atomOwner ⟨9599,by decide⟩) 135 (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) (⟨445243,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9599_valid endpointValue9600_valid endpointPass9599_10
theorem atomReplay9599 : Numerics.SpanFeatureBounds (atomOwner ⟨9599,by decide⟩) (atomSpan ⟨9599,by decide⟩) (atomLeft ⟨9599,by decide⟩) (atomRight ⟨9599,by decide⟩) := by
  have hs : atomSpan ⟨9599,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9599,by decide⟩ = (⟨30774893113,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9599,by decide⟩ = (⟨445243,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9599_0_0j0
  · exact n9599_0_0j1
  · exact n9599_0_0j2
  · exact n9599_0_0j3
  · exact n9599_0_0j4
  · exact n9599_0_0j5
  · exact n9599_0_0j6
  · exact n9599_0_0j7
  · exact n9599_0_0j8
  · exact n9599_0_0j9
  · exact n9599_0_0j10

theorem replayPart299 : CoversIndices AtomReplayed 9568 9600 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9568 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9568
  · intro h
    exact atomReplay9569
  · intro h
    exact atomReplay9570
  · intro h
    exact atomReplay9571
  · intro h
    exact atomReplay9572
  · intro h
    exact atomReplay9573
  · intro h
    exact atomReplay9574
  · intro h
    exact atomReplay9575
  · intro h
    exact atomReplay9576
  · intro h
    exact atomReplay9577
  · intro h
    exact atomReplay9578
  · intro h
    exact atomReplay9579
  · intro h
    exact atomReplay9580
  · intro h
    exact atomReplay9581
  · intro h
    exact atomReplay9582
  · intro h
    exact atomReplay9583
  · intro h
    exact atomReplay9584
  · intro h
    exact atomReplay9585
  · intro h
    exact atomReplay9586
  · intro h
    exact atomReplay9587
  · intro h
    exact atomReplay9588
  · intro h
    exact atomReplay9589
  · intro h
    exact atomReplay9590
  · intro h
    exact atomReplay9591
  · intro h
    exact atomReplay9592
  · intro h
    exact atomReplay9593
  · intro h
    exact atomReplay9594
  · intro h
    exact atomReplay9595
  · intro h
    exact atomReplay9596
  · intro h
    exact atomReplay9597
  · intro h
    exact atomReplay9598
  · intro h
    exact atomReplay9599
end Frankl.CertificateFeature
