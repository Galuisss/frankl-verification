import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part123
import Frankl.CertificateFeatureReplay.Part121
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3936_0_0j0 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t0
private theorem n3936_0_0j1 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t1
private theorem n3936_0_0j2 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t2
private theorem n3936_0_0j3 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t3
private theorem n3936_0_0j5 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t5
private theorem n3936_0_0j6 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3936_0_0v (fun _ => activeSpan126) n3936_0_0t6
private theorem n3936_0_0j7 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t7
private theorem n3936_0_0j8 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t8
private theorem n3936_0_0j9 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3936_0_0v (by simp) n3936_0_0t9
private theorem n3936_0_0j4 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3936_valid endpointValue3937_valid endpointPass3936_4
private theorem n3936_0_0j10 : SpanFeatureComponent (atomOwner ⟨3936,by decide⟩) 126 (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) (⟨55993987,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3936_valid endpointValue3937_valid endpointPass3936_10
theorem atomReplay3936 : Numerics.SpanFeatureBounds (atomOwner ⟨3936,by decide⟩) (atomSpan ⟨3936,by decide⟩) (atomLeft ⟨3936,by decide⟩) (atomRight ⟨3936,by decide⟩) := by
  have hs : atomSpan ⟨3936,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3936,by decide⟩ = (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3936,by decide⟩ = (⟨55993987,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3936_0_0j0
  · exact n3936_0_0j1
  · exact n3936_0_0j2
  · exact n3936_0_0j3
  · exact n3936_0_0j4
  · exact n3936_0_0j5
  · exact n3936_0_0j6
  · exact n3936_0_0j7
  · exact n3936_0_0j8
  · exact n3936_0_0j9
  · exact n3936_0_0j10
private theorem n3937_0_0j0 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t0
private theorem n3937_0_0j1 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t1
private theorem n3937_0_0j2 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t2
private theorem n3937_0_0j3 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t3
private theorem n3937_0_0j5 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t5
private theorem n3937_0_0j6 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3937_0_0v (fun _ => activeSpan126) n3937_0_0t6
private theorem n3937_0_0j7 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t7
private theorem n3937_0_0j8 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t8
private theorem n3937_0_0j9 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3937_0_0v (by simp) n3937_0_0t9
private theorem n3937_0_0j4 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3937_valid endpointValue3938_valid endpointPass3937_4
private theorem n3937_0_0j10 : SpanFeatureComponent (atomOwner ⟨3937,by decide⟩) 126 (⟨55993987,88473600,by decide,by decide⟩ : ℚ) (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3937_valid endpointValue3938_valid endpointPass3937_10
theorem atomReplay3937 : Numerics.SpanFeatureBounds (atomOwner ⟨3937,by decide⟩) (atomSpan ⟨3937,by decide⟩) (atomLeft ⟨3937,by decide⟩) (atomRight ⟨3937,by decide⟩) := by
  have hs : atomSpan ⟨3937,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3937,by decide⟩ = (⟨55993987,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3937,by decide⟩ = (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3937_0_0j0
  · exact n3937_0_0j1
  · exact n3937_0_0j2
  · exact n3937_0_0j3
  · exact n3937_0_0j4
  · exact n3937_0_0j5
  · exact n3937_0_0j6
  · exact n3937_0_0j7
  · exact n3937_0_0j8
  · exact n3937_0_0j9
  · exact n3937_0_0j10
private theorem n3938_0_0j0 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t0
private theorem n3938_0_0j1 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t1
private theorem n3938_0_0j2 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t2
private theorem n3938_0_0j3 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t3
private theorem n3938_0_0j5 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t5
private theorem n3938_0_0j6 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3938_0_0v (fun _ => activeSpan126) n3938_0_0t6
private theorem n3938_0_0j7 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t7
private theorem n3938_0_0j8 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t8
private theorem n3938_0_0j9 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3938_0_0v (by simp) n3938_0_0t9
private theorem n3938_0_0j4 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3938_valid endpointValue3939_valid endpointPass3938_4
private theorem n3938_0_0j10 : SpanFeatureComponent (atomOwner ⟨3938,by decide⟩) 126 (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) (⟨132730537,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3938_valid endpointValue3939_valid endpointPass3938_10
theorem atomReplay3938 : Numerics.SpanFeatureBounds (atomOwner ⟨3938,by decide⟩) (atomSpan ⟨3938,by decide⟩) (atomLeft ⟨3938,by decide⟩) (atomRight ⟨3938,by decide⟩) := by
  have hs : atomSpan ⟨3938,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3938,by decide⟩ = (⟨28669358791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3938,by decide⟩ = (⟨132730537,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3938_0_0j0
  · exact n3938_0_0j1
  · exact n3938_0_0j2
  · exact n3938_0_0j3
  · exact n3938_0_0j4
  · exact n3938_0_0j5
  · exact n3938_0_0j6
  · exact n3938_0_0j7
  · exact n3938_0_0j8
  · exact n3938_0_0j9
  · exact n3938_0_0j10
private theorem n3939_0_0j0 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t0
private theorem n3939_0_0j1 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t1
private theorem n3939_0_0j2 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t2
private theorem n3939_0_0j3 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t3
private theorem n3939_0_0j5 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t5
private theorem n3939_0_0j6 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3939_0_0v (fun _ => activeSpan126) n3939_0_0t6
private theorem n3939_0_0j7 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t7
private theorem n3939_0_0j8 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t8
private theorem n3939_0_0j9 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3939_0_0v (by simp) n3939_0_0t9
private theorem n3939_0_0j4 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3939_valid endpointValue3940_valid endpointPass3939_4
private theorem n3939_0_0j10 : SpanFeatureComponent (atomOwner ⟨3939,by decide⟩) 126 (⟨132730537,209715200,by decide,by decide⟩ : ℚ) (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3939_valid endpointValue3940_valid endpointPass3939_10
theorem atomReplay3939 : Numerics.SpanFeatureBounds (atomOwner ⟨3939,by decide⟩) (atomSpan ⟨3939,by decide⟩) (atomLeft ⟨3939,by decide⟩) (atomRight ⟨3939,by decide⟩) := by
  have hs : atomSpan ⟨3939,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3939,by decide⟩ = (⟨132730537,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3939,by decide⟩ = (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3939_0_0j0
  · exact n3939_0_0j1
  · exact n3939_0_0j2
  · exact n3939_0_0j3
  · exact n3939_0_0j4
  · exact n3939_0_0j5
  · exact n3939_0_0j6
  · exact n3939_0_0j7
  · exact n3939_0_0j8
  · exact n3939_0_0j9
  · exact n3939_0_0j10
private theorem n3940_0_0j0 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t0
private theorem n3940_0_0j1 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t1
private theorem n3940_0_0j2 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t2
private theorem n3940_0_0j3 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t3
private theorem n3940_0_0j5 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t5
private theorem n3940_0_0j6 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3940_0_0v (fun _ => activeSpan126) n3940_0_0t6
private theorem n3940_0_0j7 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t7
private theorem n3940_0_0j8 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t8
private theorem n3940_0_0j9 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3940_0_0v (by simp) n3940_0_0t9
private theorem n3940_0_0j4 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3940_valid endpointValue3941_valid endpointPass3940_4
private theorem n3940_0_0j10 : SpanFeatureComponent (atomOwner ⟨3940,by decide⟩) 126 (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) (⟨447979213,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3940_valid endpointValue3941_valid endpointPass3940_10
theorem atomReplay3940 : Numerics.SpanFeatureBounds (atomOwner ⟨3940,by decide⟩) (atomSpan ⟨3940,by decide⟩) (atomLeft ⟨3940,by decide⟩) (atomRight ⟨3940,by decide⟩) := by
  have hs : atomSpan ⟨3940,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3940,by decide⟩ = (⟨28670232941,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3940,by decide⟩ = (⟨447979213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3940_0_0j0
  · exact n3940_0_0j1
  · exact n3940_0_0j2
  · exact n3940_0_0j3
  · exact n3940_0_0j4
  · exact n3940_0_0j5
  · exact n3940_0_0j6
  · exact n3940_0_0j7
  · exact n3940_0_0j8
  · exact n3940_0_0j9
  · exact n3940_0_0j10
private theorem n3941_0_0j0 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t0
private theorem n3941_0_0j1 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t1
private theorem n3941_0_0j2 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t2
private theorem n3941_0_0j3 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t3
private theorem n3941_0_0j5 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t5
private theorem n3941_0_0j6 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3941_0_0v (fun _ => activeSpan126) n3941_0_0t6
private theorem n3941_0_0j7 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t7
private theorem n3941_0_0j8 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t8
private theorem n3941_0_0j9 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3941_0_0v (by simp) n3941_0_0t9
private theorem n3941_0_0j4 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3941_valid endpointValue3942_valid endpointPass3941_4
private theorem n3941_0_0j10 : SpanFeatureComponent (atomOwner ⟨3941,by decide⟩) 126 (⟨447979213,707788800,by decide,by decide⟩ : ℚ) (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3941_valid endpointValue3942_valid endpointPass3941_10
theorem atomReplay3941 : Numerics.SpanFeatureBounds (atomOwner ⟨3941,by decide⟩) (atomSpan ⟨3941,by decide⟩) (atomLeft ⟨3941,by decide⟩) (atomRight ⟨3941,by decide⟩) := by
  have hs : atomSpan ⟨3941,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3941,by decide⟩ = (⟨447979213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3941,by decide⟩ = (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3941_0_0j0
  · exact n3941_0_0j1
  · exact n3941_0_0j2
  · exact n3941_0_0j3
  · exact n3941_0_0j4
  · exact n3941_0_0j5
  · exact n3941_0_0j6
  · exact n3941_0_0j7
  · exact n3941_0_0j8
  · exact n3941_0_0j9
  · exact n3941_0_0j10
private theorem n3942_0_0j0 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t0
private theorem n3942_0_0j1 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t1
private theorem n3942_0_0j2 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t2
private theorem n3942_0_0j3 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t3
private theorem n3942_0_0j5 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t5
private theorem n3942_0_0j6 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3942_0_0v (fun _ => activeSpan126) n3942_0_0t6
private theorem n3942_0_0j7 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t7
private theorem n3942_0_0j8 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t8
private theorem n3942_0_0j9 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3942_0_0v (by simp) n3942_0_0t9
private theorem n3942_0_0j4 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3942_valid endpointValue3943_valid endpointPass3942_4
private theorem n3942_0_0j10 : SpanFeatureComponent (atomOwner ⟨3942,by decide⟩) 126 (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3942_valid endpointValue3943_valid endpointPass3942_10
theorem atomReplay3942 : Numerics.SpanFeatureBounds (atomOwner ⟨3942,by decide⟩) (atomSpan ⟨3942,by decide⟩) (atomLeft ⟨3942,by decide⟩) (atomRight ⟨3942,by decide⟩) := by
  have hs : atomSpan ⟨3942,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3942,by decide⟩ = (⟨1061892817,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3942,by decide⟩ = (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3942_0_0j0
  · exact n3942_0_0j1
  · exact n3942_0_0j2
  · exact n3942_0_0j3
  · exact n3942_0_0j4
  · exact n3942_0_0j5
  · exact n3942_0_0j6
  · exact n3942_0_0j7
  · exact n3942_0_0j8
  · exact n3942_0_0j9
  · exact n3942_0_0j10
private theorem n3943_0_0j0 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t0
private theorem n3943_0_0j1 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t1
private theorem n3943_0_0j2 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t2
private theorem n3943_0_0j3 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t3
private theorem n3943_0_0j5 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t5
private theorem n3943_0_0j6 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3943_0_0v (fun _ => activeSpan126) n3943_0_0t6
private theorem n3943_0_0j7 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t7
private theorem n3943_0_0j8 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t8
private theorem n3943_0_0j9 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3943_0_0v (by simp) n3943_0_0t9
private theorem n3943_0_0j4 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3943_valid endpointValue3944_valid endpointPass3943_4
private theorem n3943_0_0j10 : SpanFeatureComponent (atomOwner ⟨3943,by decide⟩) 126 (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3943_valid endpointValue3944_valid endpointPass3943_10
theorem atomReplay3943 : Numerics.SpanFeatureBounds (atomOwner ⟨3943,by decide⟩) (atomSpan ⟨3943,by decide⟩) (atomLeft ⟨3943,by decide⟩) (atomRight ⟨3943,by decide⟩) := by
  have hs : atomSpan ⟨3943,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3943,by decide⟩ = (⟨3583942777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3943,by decide⟩ = (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3943_0_0j0
  · exact n3943_0_0j1
  · exact n3943_0_0j2
  · exact n3943_0_0j3
  · exact n3943_0_0j4
  · exact n3943_0_0j5
  · exact n3943_0_0j6
  · exact n3943_0_0j7
  · exact n3943_0_0j8
  · exact n3943_0_0j9
  · exact n3943_0_0j10
private theorem n3944_0_0j0 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t0
private theorem n3944_0_0j1 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t1
private theorem n3944_0_0j2 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t2
private theorem n3944_0_0j3 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t3
private theorem n3944_0_0j5 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t5
private theorem n3944_0_0j6 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3944_0_0v (fun _ => activeSpan126) n3944_0_0t6
private theorem n3944_0_0j7 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t7
private theorem n3944_0_0j8 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t8
private theorem n3944_0_0j9 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3944_0_0v (by simp) n3944_0_0t9
private theorem n3944_0_0j4 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3944_valid endpointValue3945_valid endpointPass3944_4
private theorem n3944_0_0j10 : SpanFeatureComponent (atomOwner ⟨3944,by decide⟩) 126 (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) (⟨259263,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3944_valid endpointValue3945_valid endpointPass3944_10
theorem atomReplay3944 : Numerics.SpanFeatureBounds (atomOwner ⟨3944,by decide⟩) (atomSpan ⟨3944,by decide⟩) (atomLeft ⟨3944,by decide⟩) (atomRight ⟨3944,by decide⟩) := by
  have hs : atomSpan ⟨3944,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3944,by decide⟩ = (⟨28671978097,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3944,by decide⟩ = (⟨259263,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3944_0_0j0
  · exact n3944_0_0j1
  · exact n3944_0_0j2
  · exact n3944_0_0j3
  · exact n3944_0_0j4
  · exact n3944_0_0j5
  · exact n3944_0_0j6
  · exact n3944_0_0j7
  · exact n3944_0_0j8
  · exact n3944_0_0j9
  · exact n3944_0_0j10
private theorem n3945_0_0j0 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t0
private theorem n3945_0_0j1 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t1
private theorem n3945_0_0j2 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t2
private theorem n3945_0_0j3 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t3
private theorem n3945_0_0j5 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t5
private theorem n3945_0_0j6 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3945_0_0v (fun _ => activeSpan126) n3945_0_0t6
private theorem n3945_0_0j7 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t7
private theorem n3945_0_0j8 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t8
private theorem n3945_0_0j9 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3945_0_0v (by simp) n3945_0_0t9
private theorem n3945_0_0j4 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3945_valid endpointValue3946_valid endpointPass3945_4
private theorem n3945_0_0j10 : SpanFeatureComponent (atomOwner ⟨3945,by decide⟩) 126 (⟨259263,409600,by decide,by decide⟩ : ℚ) (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3945_valid endpointValue3946_valid endpointPass3945_10
theorem atomReplay3945 : Numerics.SpanFeatureBounds (atomOwner ⟨3945,by decide⟩) (atomSpan ⟨3945,by decide⟩) (atomLeft ⟨3945,by decide⟩) (atomRight ⟨3945,by decide⟩) := by
  have hs : atomSpan ⟨3945,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3945,by decide⟩ = (⟨259263,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3945,by decide⟩ = (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3945_0_0j0
  · exact n3945_0_0j1
  · exact n3945_0_0j2
  · exact n3945_0_0j3
  · exact n3945_0_0j4
  · exact n3945_0_0j5
  · exact n3945_0_0j6
  · exact n3945_0_0j7
  · exact n3945_0_0j8
  · exact n3945_0_0j9
  · exact n3945_0_0j10
private theorem n3946_0_0j0 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t0
private theorem n3946_0_0j1 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t1
private theorem n3946_0_0j2 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t2
private theorem n3946_0_0j3 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t3
private theorem n3946_0_0j5 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t5
private theorem n3946_0_0j6 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3946_0_0v (fun _ => activeSpan126) n3946_0_0t6
private theorem n3946_0_0j7 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t7
private theorem n3946_0_0j8 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t8
private theorem n3946_0_0j9 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3946_0_0v (by simp) n3946_0_0t9
private theorem n3946_0_0j4 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3946_valid endpointValue3947_valid endpointPass3946_4
private theorem n3946_0_0j10 : SpanFeatureComponent (atomOwner ⟨3946,by decide⟩) 126 (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3946_valid endpointValue3947_valid endpointPass3946_10
theorem atomReplay3946 : Numerics.SpanFeatureBounds (atomOwner ⟨3946,by decide⟩) (atomSpan ⟨3946,by decide⟩) (atomLeft ⟨3946,by decide⟩) (atomRight ⟨3946,by decide⟩) := by
  have hs : atomSpan ⟨3946,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3946,by decide⟩ = (⟨28672849007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3946,by decide⟩ = (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3946_0_0j0
  · exact n3946_0_0j1
  · exact n3946_0_0j2
  · exact n3946_0_0j3
  · exact n3946_0_0j4
  · exact n3946_0_0j5
  · exact n3946_0_0j6
  · exact n3946_0_0j7
  · exact n3946_0_0j8
  · exact n3946_0_0j9
  · exact n3946_0_0j10
private theorem n3947_0_0j0 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t0
private theorem n3947_0_0j1 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t1
private theorem n3947_0_0j2 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t2
private theorem n3947_0_0j3 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t3
private theorem n3947_0_0j5 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t5
private theorem n3947_0_0j6 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3947_0_0v (fun _ => activeSpan126) n3947_0_0t6
private theorem n3947_0_0j7 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t7
private theorem n3947_0_0j8 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t8
private theorem n3947_0_0j9 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3947_0_0v (by simp) n3947_0_0t9
private theorem n3947_0_0j4 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3947_valid endpointValue3948_valid endpointPass3947_4
private theorem n3947_0_0j10 : SpanFeatureComponent (atomOwner ⟨3947,by decide⟩) 126 (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3947_valid endpointValue3948_valid endpointPass3947_10
theorem atomReplay3947 : Numerics.SpanFeatureBounds (atomOwner ⟨3947,by decide⟩) (atomSpan ⟨3947,by decide⟩) (atomLeft ⟨3947,by decide⟩) (atomRight ⟨3947,by decide⟩) := by
  have hs : atomSpan ⟨3947,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3947,by decide⟩ = (⟨3584160503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3947,by decide⟩ = (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3947_0_0j0
  · exact n3947_0_0j1
  · exact n3947_0_0j2
  · exact n3947_0_0j3
  · exact n3947_0_0j4
  · exact n3947_0_0j5
  · exact n3947_0_0j6
  · exact n3947_0_0j7
  · exact n3947_0_0j8
  · exact n3947_0_0j9
  · exact n3947_0_0j10
private theorem n3948_0_0j0 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t0
private theorem n3948_0_0j1 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t1
private theorem n3948_0_0j2 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t2
private theorem n3948_0_0j3 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t3
private theorem n3948_0_0j5 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t5
private theorem n3948_0_0j6 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3948_0_0v (fun _ => activeSpan126) n3948_0_0t6
private theorem n3948_0_0j7 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t7
private theorem n3948_0_0j8 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t8
private theorem n3948_0_0j9 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3948_0_0v (by simp) n3948_0_0t9
private theorem n3948_0_0j4 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3948_valid endpointValue3949_valid endpointPass3948_4
private theorem n3948_0_0j10 : SpanFeatureComponent (atomOwner ⟨3948,by decide⟩) 126 (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) (⟨448033643,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3948_valid endpointValue3949_valid endpointPass3948_10
theorem atomReplay3948 : Numerics.SpanFeatureBounds (atomOwner ⟨3948,by decide⟩) (atomSpan ⟨3948,by decide⟩) (atomLeft ⟨3948,by decide⟩) (atomRight ⟨3948,by decide⟩) := by
  have hs : atomSpan ⟨3948,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3948,by decide⟩ = (⟨1061989583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3948,by decide⟩ = (⟨448033643,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3948_0_0j0
  · exact n3948_0_0j1
  · exact n3948_0_0j2
  · exact n3948_0_0j3
  · exact n3948_0_0j4
  · exact n3948_0_0j5
  · exact n3948_0_0j6
  · exact n3948_0_0j7
  · exact n3948_0_0j8
  · exact n3948_0_0j9
  · exact n3948_0_0j10
private theorem n3949_0_0j0 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t0
private theorem n3949_0_0j1 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t1
private theorem n3949_0_0j2 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t2
private theorem n3949_0_0j3 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t3
private theorem n3949_0_0j5 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t5
private theorem n3949_0_0j6 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3949_0_0v (fun _ => activeSpan126) n3949_0_0t6
private theorem n3949_0_0j7 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t7
private theorem n3949_0_0j8 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t8
private theorem n3949_0_0j9 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3949_0_0v (by simp) n3949_0_0t9
private theorem n3949_0_0j4 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3949_valid endpointValue3950_valid endpointPass3949_4
private theorem n3949_0_0j10 : SpanFeatureComponent (atomOwner ⟨3949,by decide⟩) 126 (⟨448033643,707788800,by decide,by decide⟩ : ℚ) (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3949_valid endpointValue3950_valid endpointPass3949_10
theorem atomReplay3949 : Numerics.SpanFeatureBounds (atomOwner ⟨3949,by decide⟩) (atomSpan ⟨3949,by decide⟩) (atomLeft ⟨3949,by decide⟩) (atomRight ⟨3949,by decide⟩) := by
  have hs : atomSpan ⟨3949,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3949,by decide⟩ = (⟨448033643,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3949,by decide⟩ = (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3949_0_0j0
  · exact n3949_0_0j1
  · exact n3949_0_0j2
  · exact n3949_0_0j3
  · exact n3949_0_0j4
  · exact n3949_0_0j5
  · exact n3949_0_0j6
  · exact n3949_0_0j7
  · exact n3949_0_0j8
  · exact n3949_0_0j9
  · exact n3949_0_0j10
private theorem n3950_0_0j0 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t0
private theorem n3950_0_0j1 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t1
private theorem n3950_0_0j2 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t2
private theorem n3950_0_0j3 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t3
private theorem n3950_0_0j5 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t5
private theorem n3950_0_0j6 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3950_0_0v (fun _ => activeSpan126) n3950_0_0t6
private theorem n3950_0_0j7 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t7
private theorem n3950_0_0j8 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t8
private theorem n3950_0_0j9 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3950_0_0v (by simp) n3950_0_0t9
private theorem n3950_0_0j4 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3950_valid endpointValue3951_valid endpointPass3950_4
private theorem n3950_0_0j10 : SpanFeatureComponent (atomOwner ⟨3950,by decide⟩) 126 (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) (⟨132754727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3950_valid endpointValue3951_valid endpointPass3950_10
theorem atomReplay3950 : Numerics.SpanFeatureBounds (atomOwner ⟨3950,by decide⟩) (atomSpan ⟨3950,by decide⟩) (atomLeft ⟨3950,by decide⟩) (atomRight ⟨3950,by decide⟩) := by
  have hs : atomSpan ⟨3950,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3950,by decide⟩ = (⟨28674587251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3950,by decide⟩ = (⟨132754727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3950_0_0j0
  · exact n3950_0_0j1
  · exact n3950_0_0j2
  · exact n3950_0_0j3
  · exact n3950_0_0j4
  · exact n3950_0_0j5
  · exact n3950_0_0j6
  · exact n3950_0_0j7
  · exact n3950_0_0j8
  · exact n3950_0_0j9
  · exact n3950_0_0j10
private theorem n3951_0_0j0 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t0
private theorem n3951_0_0j1 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t1
private theorem n3951_0_0j2 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t2
private theorem n3951_0_0j3 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t3
private theorem n3951_0_0j5 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t5
private theorem n3951_0_0j6 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3951_0_0v (fun _ => activeSpan126) n3951_0_0t6
private theorem n3951_0_0j7 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t7
private theorem n3951_0_0j8 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t8
private theorem n3951_0_0j9 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3951_0_0v (by simp) n3951_0_0t9
private theorem n3951_0_0j4 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3951_valid endpointValue3952_valid endpointPass3951_4
private theorem n3951_0_0j10 : SpanFeatureComponent (atomOwner ⟨3951,by decide⟩) 126 (⟨132754727,209715200,by decide,by decide⟩ : ℚ) (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3951_valid endpointValue3952_valid endpointPass3951_10
theorem atomReplay3951 : Numerics.SpanFeatureBounds (atomOwner ⟨3951,by decide⟩) (atomSpan ⟨3951,by decide⟩) (atomLeft ⟨3951,by decide⟩) (atomRight ⟨3951,by decide⟩) := by
  have hs : atomSpan ⟨3951,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3951,by decide⟩ = (⟨132754727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3951,by decide⟩ = (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3951_0_0j0
  · exact n3951_0_0j1
  · exact n3951_0_0j2
  · exact n3951_0_0j3
  · exact n3951_0_0j4
  · exact n3951_0_0j5
  · exact n3951_0_0j6
  · exact n3951_0_0j7
  · exact n3951_0_0j8
  · exact n3951_0_0j9
  · exact n3951_0_0j10
private theorem n3952_0_0j0 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t0
private theorem n3952_0_0j1 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t1
private theorem n3952_0_0j2 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t2
private theorem n3952_0_0j3 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t3
private theorem n3952_0_0j5 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t5
private theorem n3952_0_0j6 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3952_0_0v (fun _ => activeSpan126) n3952_0_0t6
private theorem n3952_0_0j7 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t7
private theorem n3952_0_0j8 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t8
private theorem n3952_0_0j9 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3952_0_0v (by simp) n3952_0_0t9
private theorem n3952_0_0j4 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3952_valid endpointValue3953_valid endpointPass3952_4
private theorem n3952_0_0j10 : SpanFeatureComponent (atomOwner ⟨3952,by decide⟩) 126 (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) (⟨56007593,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3952_valid endpointValue3953_valid endpointPass3952_10
theorem atomReplay3952 : Numerics.SpanFeatureBounds (atomOwner ⟨3952,by decide⟩) (atomSpan ⟨3952,by decide⟩) (atomLeft ⟨3952,by decide⟩) (atomRight ⟨3952,by decide⟩) := by
  have hs : atomSpan ⟨3952,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3952,by decide⟩ = (⟨28675454489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3952,by decide⟩ = (⟨56007593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3952_0_0j0
  · exact n3952_0_0j1
  · exact n3952_0_0j2
  · exact n3952_0_0j3
  · exact n3952_0_0j4
  · exact n3952_0_0j5
  · exact n3952_0_0j6
  · exact n3952_0_0j7
  · exact n3952_0_0j8
  · exact n3952_0_0j9
  · exact n3952_0_0j10
private theorem n3953_0_0j0 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t0
private theorem n3953_0_0j1 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t1
private theorem n3953_0_0j2 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t2
private theorem n3953_0_0j3 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t3
private theorem n3953_0_0j5 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t5
private theorem n3953_0_0j6 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3953_0_0v (fun _ => activeSpan126) n3953_0_0t6
private theorem n3953_0_0j7 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t7
private theorem n3953_0_0j8 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t8
private theorem n3953_0_0j9 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3953_0_0v (by simp) n3953_0_0t9
private theorem n3953_0_0j4 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3953_valid endpointValue3954_valid endpointPass3953_4
private theorem n3953_0_0j10 : SpanFeatureComponent (atomOwner ⟨3953,by decide⟩) 126 (⟨56007593,88473600,by decide,by decide⟩ : ℚ) (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3953_valid endpointValue3954_valid endpointPass3953_10
theorem atomReplay3953 : Numerics.SpanFeatureBounds (atomOwner ⟨3953,by decide⟩) (atomSpan ⟨3953,by decide⟩) (atomLeft ⟨3953,by decide⟩) (atomRight ⟨3953,by decide⟩) := by
  have hs : atomSpan ⟨3953,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3953,by decide⟩ = (⟨56007593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3953,by decide⟩ = (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3953_0_0j0
  · exact n3953_0_0j1
  · exact n3953_0_0j2
  · exact n3953_0_0j3
  · exact n3953_0_0j4
  · exact n3953_0_0j5
  · exact n3953_0_0j6
  · exact n3953_0_0j7
  · exact n3953_0_0j8
  · exact n3953_0_0j9
  · exact n3953_0_0j10
private theorem n3954_0_0j0 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t0
private theorem n3954_0_0j1 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t1
private theorem n3954_0_0j2 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t2
private theorem n3954_0_0j3 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t3
private theorem n3954_0_0j5 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t5
private theorem n3954_0_0j6 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3954_0_0v (fun _ => activeSpan126) n3954_0_0t6
private theorem n3954_0_0j7 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t7
private theorem n3954_0_0j8 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t8
private theorem n3954_0_0j9 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3954_0_0v (by simp) n3954_0_0t9
private theorem n3954_0_0j4 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3954_valid endpointValue3955_valid endpointPass3954_4
private theorem n3954_0_0j10 : SpanFeatureComponent (atomOwner ⟨3954,by decide⟩) 126 (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3954_valid endpointValue3955_valid endpointPass3954_10
theorem atomReplay3954 : Numerics.SpanFeatureBounds (atomOwner ⟨3954,by decide⟩) (atomSpan ⟨3954,by decide⟩) (atomLeft ⟨3954,by decide⟩) (atomRight ⟨3954,by decide⟩) := by
  have hs : atomSpan ⟨3954,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3954,by decide⟩ = (⟨1062085941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3954,by decide⟩ = (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3954_0_0j0
  · exact n3954_0_0j1
  · exact n3954_0_0j2
  · exact n3954_0_0j3
  · exact n3954_0_0j4
  · exact n3954_0_0j5
  · exact n3954_0_0j6
  · exact n3954_0_0j7
  · exact n3954_0_0j8
  · exact n3954_0_0j9
  · exact n3954_0_0j10
private theorem n3955_0_0j0 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t0
private theorem n3955_0_0j1 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t1
private theorem n3955_0_0j2 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t2
private theorem n3955_0_0j3 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t3
private theorem n3955_0_0j5 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t5
private theorem n3955_0_0j6 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3955_0_0v (fun _ => activeSpan126) n3955_0_0t6
private theorem n3955_0_0j7 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t7
private theorem n3955_0_0j8 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t8
private theorem n3955_0_0j9 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3955_0_0v (by simp) n3955_0_0t9
private theorem n3955_0_0j4 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3955_valid endpointValue3956_valid endpointPass3955_4
private theorem n3955_0_0j10 : SpanFeatureComponent (atomOwner ⟨3955,by decide⟩) 126 (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3955_valid endpointValue3956_valid endpointPass3955_10
theorem atomReplay3955 : Numerics.SpanFeatureBounds (atomOwner ⟨3955,by decide⟩) (atomSpan ⟨3955,by decide⟩) (atomLeft ⟨3955,by decide⟩) (atomRight ⟨3955,by decide⟩) := by
  have hs : atomSpan ⟨3955,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3955,by decide⟩ = (⟨3584594107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3955,by decide⟩ = (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3955_0_0j0
  · exact n3955_0_0j1
  · exact n3955_0_0j2
  · exact n3955_0_0j3
  · exact n3955_0_0j4
  · exact n3955_0_0j5
  · exact n3955_0_0j6
  · exact n3955_0_0j7
  · exact n3955_0_0j8
  · exact n3955_0_0j9
  · exact n3955_0_0j10
private theorem n3956_0_0j0 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t0
private theorem n3956_0_0j1 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t1
private theorem n3956_0_0j2 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t2
private theorem n3956_0_0j3 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t3
private theorem n3956_0_0j5 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t5
private theorem n3956_0_0j6 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3956_0_0v (fun _ => activeSpan126) n3956_0_0t6
private theorem n3956_0_0j7 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t7
private theorem n3956_0_0j8 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t8
private theorem n3956_0_0j9 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3956_0_0v (by simp) n3956_0_0t9
private theorem n3956_0_0j4 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3956_valid endpointValue3957_valid endpointPass3956_4
private theorem n3956_0_0j10 : SpanFeatureComponent (atomOwner ⟨3956,by decide⟩) 126 (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) (⟨16595843,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3956_valid endpointValue3957_valid endpointPass3956_10
theorem atomReplay3956 : Numerics.SpanFeatureBounds (atomOwner ⟨3956,by decide⟩) (atomSpan ⟨3956,by decide⟩) (atomLeft ⟨3956,by decide⟩) (atomRight ⟨3956,by decide⟩) := by
  have hs : atomSpan ⟨3956,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3956,by decide⟩ = (⟨28677184957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3956,by decide⟩ = (⟨16595843,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3956_0_0j0
  · exact n3956_0_0j1
  · exact n3956_0_0j2
  · exact n3956_0_0j3
  · exact n3956_0_0j4
  · exact n3956_0_0j5
  · exact n3956_0_0j6
  · exact n3956_0_0j7
  · exact n3956_0_0j8
  · exact n3956_0_0j9
  · exact n3956_0_0j10
private theorem n3957_0_0j0 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t0
private theorem n3957_0_0j1 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t1
private theorem n3957_0_0j2 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t2
private theorem n3957_0_0j3 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t3
private theorem n3957_0_0j5 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t5
private theorem n3957_0_0j6 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3957_0_0v (fun _ => activeSpan126) n3957_0_0t6
private theorem n3957_0_0j7 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t7
private theorem n3957_0_0j8 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t8
private theorem n3957_0_0j9 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3957_0_0v (by simp) n3957_0_0t9
private theorem n3957_0_0j4 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3957_valid endpointValue3958_valid endpointPass3957_4
private theorem n3957_0_0j10 : SpanFeatureComponent (atomOwner ⟨3957,by decide⟩) 126 (⟨16595843,26214400,by decide,by decide⟩ : ℚ) (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3957_valid endpointValue3958_valid endpointPass3957_10
theorem atomReplay3957 : Numerics.SpanFeatureBounds (atomOwner ⟨3957,by decide⟩) (atomSpan ⟨3957,by decide⟩) (atomLeft ⟨3957,by decide⟩) (atomRight ⟨3957,by decide⟩) := by
  have hs : atomSpan ⟨3957,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3957,by decide⟩ = (⟨16595843,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3957,by decide⟩ = (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3957_0_0j0
  · exact n3957_0_0j1
  · exact n3957_0_0j2
  · exact n3957_0_0j3
  · exact n3957_0_0j4
  · exact n3957_0_0j5
  · exact n3957_0_0j6
  · exact n3957_0_0j7
  · exact n3957_0_0j8
  · exact n3957_0_0j9
  · exact n3957_0_0j10
private theorem n3958_0_0j0 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t0
private theorem n3958_0_0j1 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t1
private theorem n3958_0_0j2 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t2
private theorem n3958_0_0j3 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t3
private theorem n3958_0_0j5 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t5
private theorem n3958_0_0j6 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3958_0_0v (fun _ => activeSpan126) n3958_0_0t6
private theorem n3958_0_0j7 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t7
private theorem n3958_0_0j8 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t8
private theorem n3958_0_0j9 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3958_0_0v (by simp) n3958_0_0t9
private theorem n3958_0_0j4 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3958_valid endpointValue3959_valid endpointPass3958_4
private theorem n3958_0_0j10 : SpanFeatureComponent (atomOwner ⟨3958,by decide⟩) 126 (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3958_valid endpointValue3959_valid endpointPass3958_10
theorem atomReplay3958 : Numerics.SpanFeatureBounds (atomOwner ⟨3958,by decide⟩) (atomSpan ⟨3958,by decide⟩) (atomLeft ⟨3958,by decide⟩) (atomRight ⟨3958,by decide⟩) := by
  have hs : atomSpan ⟨3958,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3958,by decide⟩ = (⟨28678048091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3958,by decide⟩ = (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3958_0_0j0
  · exact n3958_0_0j1
  · exact n3958_0_0j2
  · exact n3958_0_0j3
  · exact n3958_0_0j4
  · exact n3958_0_0j5
  · exact n3958_0_0j6
  · exact n3958_0_0j7
  · exact n3958_0_0j8
  · exact n3958_0_0j9
  · exact n3958_0_0j10
private theorem n3959_0_0j0 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t0
private theorem n3959_0_0j1 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t1
private theorem n3959_0_0j2 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t2
private theorem n3959_0_0j3 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t3
private theorem n3959_0_0j5 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t5
private theorem n3959_0_0j6 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3959_0_0v (fun _ => activeSpan126) n3959_0_0t6
private theorem n3959_0_0j7 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t7
private theorem n3959_0_0j8 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t8
private theorem n3959_0_0j9 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3959_0_0v (by simp) n3959_0_0t9
private theorem n3959_0_0j4 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3959_valid endpointValue3960_valid endpointPass3959_4
private theorem n3959_0_0j10 : SpanFeatureComponent (atomOwner ⟨3959,by decide⟩) 126 (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3959_valid endpointValue3960_valid endpointPass3959_10
theorem atomReplay3959 : Numerics.SpanFeatureBounds (atomOwner ⟨3959,by decide⟩) (atomSpan ⟨3959,by decide⟩) (atomLeft ⟨3959,by decide⟩) (atomRight ⟨3959,by decide⟩) := by
  have hs : atomSpan ⟨3959,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3959,by decide⟩ = (⟨3584809889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3959,by decide⟩ = (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3959_0_0j0
  · exact n3959_0_0j1
  · exact n3959_0_0j2
  · exact n3959_0_0j3
  · exact n3959_0_0j4
  · exact n3959_0_0j5
  · exact n3959_0_0j6
  · exact n3959_0_0j7
  · exact n3959_0_0j8
  · exact n3959_0_0j9
  · exact n3959_0_0j10
private theorem n3960_0_0j0 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t0
private theorem n3960_0_0j1 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t1
private theorem n3960_0_0j2 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t2
private theorem n3960_0_0j3 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t3
private theorem n3960_0_0j5 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t5
private theorem n3960_0_0j6 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3960_0_0v (fun _ => activeSpan126) n3960_0_0t6
private theorem n3960_0_0j7 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t7
private theorem n3960_0_0j8 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t8
private theorem n3960_0_0j9 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3960_0_0v (by simp) n3960_0_0t9
private theorem n3960_0_0j4 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3960_valid endpointValue3961_valid endpointPass3960_4
private theorem n3960_0_0j10 : SpanFeatureComponent (atomOwner ⟨3960,by decide⟩) 126 (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) (⟨109403,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3960_valid endpointValue3961_valid endpointPass3960_10
theorem atomReplay3960 : Numerics.SpanFeatureBounds (atomOwner ⟨3960,by decide⟩) (atomSpan ⟨3960,by decide⟩) (atomLeft ⟨3960,by decide⟩) (atomRight ⟨3960,by decide⟩) := by
  have hs : atomSpan ⟨3960,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3960,by decide⟩ = (⟨1062181843,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3960,by decide⟩ = (⟨109403,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3960_0_0j0
  · exact n3960_0_0j1
  · exact n3960_0_0j2
  · exact n3960_0_0j3
  · exact n3960_0_0j4
  · exact n3960_0_0j5
  · exact n3960_0_0j6
  · exact n3960_0_0j7
  · exact n3960_0_0j8
  · exact n3960_0_0j9
  · exact n3960_0_0j10
private theorem n3961_0_0j0 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t0
private theorem n3961_0_0j1 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t1
private theorem n3961_0_0j2 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t2
private theorem n3961_0_0j3 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t3
private theorem n3961_0_0j5 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t5
private theorem n3961_0_0j6 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3961_0_0v (fun _ => activeSpan126) n3961_0_0t6
private theorem n3961_0_0j7 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t7
private theorem n3961_0_0j8 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t8
private theorem n3961_0_0j9 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3961_0_0v (by simp) n3961_0_0t9
private theorem n3961_0_0j4 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3961_valid endpointValue3962_valid endpointPass3961_4
private theorem n3961_0_0j10 : SpanFeatureComponent (atomOwner ⟨3961,by decide⟩) 126 (⟨109403,172800,by decide,by decide⟩ : ℚ) (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3961_valid endpointValue3962_valid endpointPass3961_10
theorem atomReplay3961 : Numerics.SpanFeatureBounds (atomOwner ⟨3961,by decide⟩) (atomSpan ⟨3961,by decide⟩) (atomLeft ⟨3961,by decide⟩) (atomRight ⟨3961,by decide⟩) := by
  have hs : atomSpan ⟨3961,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3961,by decide⟩ = (⟨109403,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3961,by decide⟩ = (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3961_0_0j0
  · exact n3961_0_0j1
  · exact n3961_0_0j2
  · exact n3961_0_0j3
  · exact n3961_0_0j4
  · exact n3961_0_0j5
  · exact n3961_0_0j6
  · exact n3961_0_0j7
  · exact n3961_0_0j8
  · exact n3961_0_0j9
  · exact n3961_0_0j10
private theorem n3962_0_0j0 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t0
private theorem n3962_0_0j1 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t1
private theorem n3962_0_0j2 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t2
private theorem n3962_0_0j3 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t3
private theorem n3962_0_0j5 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t5
private theorem n3962_0_0j6 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3962_0_0v (fun _ => activeSpan126) n3962_0_0t6
private theorem n3962_0_0j7 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t7
private theorem n3962_0_0j8 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t8
private theorem n3962_0_0j9 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3962_0_0v (by simp) n3962_0_0t9
private theorem n3962_0_0j4 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3962_valid endpointValue3963_valid endpointPass3962_4
private theorem n3962_0_0j10 : SpanFeatureComponent (atomOwner ⟨3962,by decide⟩) 126 (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) (⟨132778701,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3962_valid endpointValue3963_valid endpointPass3962_10
theorem atomReplay3962 : Numerics.SpanFeatureBounds (atomOwner ⟨3962,by decide⟩) (atomSpan ⟨3962,by decide⟩) (atomLeft ⟨3962,by decide⟩) (atomRight ⟨3962,by decide⟩) := by
  have hs : atomSpan ⟨3962,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3962,by decide⟩ = (⟨28679769919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3962,by decide⟩ = (⟨132778701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3962_0_0j0
  · exact n3962_0_0j1
  · exact n3962_0_0j2
  · exact n3962_0_0j3
  · exact n3962_0_0j4
  · exact n3962_0_0j5
  · exact n3962_0_0j6
  · exact n3962_0_0j7
  · exact n3962_0_0j8
  · exact n3962_0_0j9
  · exact n3962_0_0j10
private theorem n3963_0_0j0 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t0
private theorem n3963_0_0j1 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t1
private theorem n3963_0_0j2 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t2
private theorem n3963_0_0j3 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t3
private theorem n3963_0_0j5 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t5
private theorem n3963_0_0j6 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3963_0_0v (fun _ => activeSpan126) n3963_0_0t6
private theorem n3963_0_0j7 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t7
private theorem n3963_0_0j8 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t8
private theorem n3963_0_0j9 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3963_0_0v (by simp) n3963_0_0t9
private theorem n3963_0_0j4 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3963_valid endpointValue3964_valid endpointPass3963_4
private theorem n3963_0_0j10 : SpanFeatureComponent (atomOwner ⟨3963,by decide⟩) 126 (⟨132778701,209715200,by decide,by decide⟩ : ℚ) (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3963_valid endpointValue3964_valid endpointPass3963_10
theorem atomReplay3963 : Numerics.SpanFeatureBounds (atomOwner ⟨3963,by decide⟩) (atomSpan ⟨3963,by decide⟩) (atomLeft ⟨3963,by decide⟩) (atomRight ⟨3963,by decide⟩) := by
  have hs : atomSpan ⟨3963,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3963,by decide⟩ = (⟨132778701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3963,by decide⟩ = (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3963_0_0j0
  · exact n3963_0_0j1
  · exact n3963_0_0j2
  · exact n3963_0_0j3
  · exact n3963_0_0j4
  · exact n3963_0_0j5
  · exact n3963_0_0j6
  · exact n3963_0_0j7
  · exact n3963_0_0j8
  · exact n3963_0_0j9
  · exact n3963_0_0j10
private theorem n3964_0_0j0 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t0
private theorem n3964_0_0j1 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t1
private theorem n3964_0_0j2 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t2
private theorem n3964_0_0j3 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t3
private theorem n3964_0_0j5 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t5
private theorem n3964_0_0j6 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3964_0_0v (fun _ => activeSpan126) n3964_0_0t6
private theorem n3964_0_0j7 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t7
private theorem n3964_0_0j8 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t8
private theorem n3964_0_0j9 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3964_0_0v (by simp) n3964_0_0t9
private theorem n3964_0_0j4 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3964_valid endpointValue3965_valid endpointPass3964_4
private theorem n3964_0_0j10 : SpanFeatureComponent (atomOwner ⟨3964,by decide⟩) 126 (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) (⟨448141519,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3964_valid endpointValue3965_valid endpointPass3964_10
theorem atomReplay3964 : Numerics.SpanFeatureBounds (atomOwner ⟨3964,by decide⟩) (atomSpan ⟨3964,by decide⟩) (atomLeft ⟨3964,by decide⟩) (atomRight ⟨3964,by decide⟩) := by
  have hs : atomSpan ⟨3964,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3964,by decide⟩ = (⟨28680628517,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3964,by decide⟩ = (⟨448141519,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3964_0_0j0
  · exact n3964_0_0j1
  · exact n3964_0_0j2
  · exact n3964_0_0j3
  · exact n3964_0_0j4
  · exact n3964_0_0j5
  · exact n3964_0_0j6
  · exact n3964_0_0j7
  · exact n3964_0_0j8
  · exact n3964_0_0j9
  · exact n3964_0_0j10
private theorem n3965_0_0j0 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t0
private theorem n3965_0_0j1 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t1
private theorem n3965_0_0j2 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t2
private theorem n3965_0_0j3 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t3
private theorem n3965_0_0j5 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t5
private theorem n3965_0_0j6 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3965_0_0v (fun _ => activeSpan126) n3965_0_0t6
private theorem n3965_0_0j7 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t7
private theorem n3965_0_0j8 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t8
private theorem n3965_0_0j9 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3965_0_0v (by simp) n3965_0_0t9
private theorem n3965_0_0j4 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3965_valid endpointValue3966_valid endpointPass3965_4
private theorem n3965_0_0j10 : SpanFeatureComponent (atomOwner ⟨3965,by decide⟩) 126 (⟨448141519,707788800,by decide,by decide⟩ : ℚ) (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3965_valid endpointValue3966_valid endpointPass3965_10
theorem atomReplay3965 : Numerics.SpanFeatureBounds (atomOwner ⟨3965,by decide⟩) (atomSpan ⟨3965,by decide⟩) (atomLeft ⟨3965,by decide⟩) (atomRight ⟨3965,by decide⟩) := by
  have hs : atomSpan ⟨3965,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3965,by decide⟩ = (⟨448141519,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3965,by decide⟩ = (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3965_0_0j0
  · exact n3965_0_0j1
  · exact n3965_0_0j2
  · exact n3965_0_0j3
  · exact n3965_0_0j4
  · exact n3965_0_0j5
  · exact n3965_0_0j6
  · exact n3965_0_0j7
  · exact n3965_0_0j8
  · exact n3965_0_0j9
  · exact n3965_0_0j10
private theorem n3966_0_0j0 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t0
private theorem n3966_0_0j1 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t1
private theorem n3966_0_0j2 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t2
private theorem n3966_0_0j3 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t3
private theorem n3966_0_0j5 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t5
private theorem n3966_0_0j6 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3966_0_0v (fun _ => activeSpan126) n3966_0_0t6
private theorem n3966_0_0j7 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t7
private theorem n3966_0_0j8 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t8
private theorem n3966_0_0j9 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3966_0_0v (by simp) n3966_0_0t9
private theorem n3966_0_0j4 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3966_valid endpointValue3967_valid endpointPass3966_4
private theorem n3966_0_0j10 : SpanFeatureComponent (atomOwner ⟨3966,by decide⟩) 126 (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3966_valid endpointValue3967_valid endpointPass3966_10
theorem atomReplay3966 : Numerics.SpanFeatureBounds (atomOwner ⟨3966,by decide⟩) (atomSpan ⟨3966,by decide⟩) (atomLeft ⟨3966,by decide⟩) (atomRight ⟨3966,by decide⟩) := by
  have hs : atomSpan ⟨3966,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3966,by decide⟩ = (⟨1062277241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3966,by decide⟩ = (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3966_0_0j0
  · exact n3966_0_0j1
  · exact n3966_0_0j2
  · exact n3966_0_0j3
  · exact n3966_0_0j4
  · exact n3966_0_0j5
  · exact n3966_0_0j6
  · exact n3966_0_0j7
  · exact n3966_0_0j8
  · exact n3966_0_0j9
  · exact n3966_0_0j10
private theorem n3967_0_0j0 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t0
private theorem n3967_0_0j1 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t1
private theorem n3967_0_0j2 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t2
private theorem n3967_0_0j3 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t3
private theorem n3967_0_0j5 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t5
private theorem n3967_0_0j6 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3967_0_0v (fun _ => activeSpan126) n3967_0_0t6
private theorem n3967_0_0j7 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t7
private theorem n3967_0_0j8 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t8
private theorem n3967_0_0j9 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3967_0_0v (by simp) n3967_0_0t9
private theorem n3967_0_0j4 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3967_valid endpointValue3968_valid endpointPass3967_4
private theorem n3967_0_0j10 : SpanFeatureComponent (atomOwner ⟨3967,by decide⟩) 126 (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3967_valid endpointValue3968_valid endpointPass3967_10
theorem atomReplay3967 : Numerics.SpanFeatureBounds (atomOwner ⟨3967,by decide⟩) (atomSpan ⟨3967,by decide⟩) (atomLeft ⟨3967,by decide⟩) (atomRight ⟨3967,by decide⟩) := by
  have hs : atomSpan ⟨3967,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3967,by decide⟩ = (⟨3585239173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3967,by decide⟩ = (⟨28682340841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3967_0_0j0
  · exact n3967_0_0j1
  · exact n3967_0_0j2
  · exact n3967_0_0j3
  · exact n3967_0_0j4
  · exact n3967_0_0j5
  · exact n3967_0_0j6
  · exact n3967_0_0j7
  · exact n3967_0_0j8
  · exact n3967_0_0j9
  · exact n3967_0_0j10

theorem replayPart123 : CoversIndices AtomReplayed 3936 3968 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3936 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3936
  · intro h
    exact atomReplay3937
  · intro h
    exact atomReplay3938
  · intro h
    exact atomReplay3939
  · intro h
    exact atomReplay3940
  · intro h
    exact atomReplay3941
  · intro h
    exact atomReplay3942
  · intro h
    exact atomReplay3943
  · intro h
    exact atomReplay3944
  · intro h
    exact atomReplay3945
  · intro h
    exact atomReplay3946
  · intro h
    exact atomReplay3947
  · intro h
    exact atomReplay3948
  · intro h
    exact atomReplay3949
  · intro h
    exact atomReplay3950
  · intro h
    exact atomReplay3951
  · intro h
    exact atomReplay3952
  · intro h
    exact atomReplay3953
  · intro h
    exact atomReplay3954
  · intro h
    exact atomReplay3955
  · intro h
    exact atomReplay3956
  · intro h
    exact atomReplay3957
  · intro h
    exact atomReplay3958
  · intro h
    exact atomReplay3959
  · intro h
    exact atomReplay3960
  · intro h
    exact atomReplay3961
  · intro h
    exact atomReplay3962
  · intro h
    exact atomReplay3963
  · intro h
    exact atomReplay3964
  · intro h
    exact atomReplay3965
  · intro h
    exact atomReplay3966
  · intro h
    exact atomReplay3967
end Frankl.CertificateFeature
