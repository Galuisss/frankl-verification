import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part120
import Frankl.CertificateFeatureReplay.Part118
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3840_0_0j0 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t0
private theorem n3840_0_0j1 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t1
private theorem n3840_0_0j2 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t2
private theorem n3840_0_0j3 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t3
private theorem n3840_0_0j5 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t5
private theorem n3840_0_0j6 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3840_0_0v (fun _ => activeSpan126) n3840_0_0t6
private theorem n3840_0_0j7 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t7
private theorem n3840_0_0j8 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t8
private theorem n3840_0_0j9 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3840_0_0v (by simp) n3840_0_0t9
private theorem n3840_0_0j4 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3840_valid endpointValue3841_valid endpointPass3840_4
private theorem n3840_0_0j10 : SpanFeatureComponent (atomOwner ⟨3840,by decide⟩) 126 (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) (⟨55911511,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3840_valid endpointValue3841_valid endpointPass3840_10
theorem atomReplay3840 : Numerics.SpanFeatureBounds (atomOwner ⟨3840,by decide⟩) (atomSpan ⟨3840,by decide⟩) (atomLeft ⟨3840,by decide⟩) (atomRight ⟨3840,by decide⟩) := by
  have hs : atomSpan ⟨3840,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3840,by decide⟩ = (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3840,by decide⟩ = (⟨55911511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3840_0_0j0
  · exact n3840_0_0j1
  · exact n3840_0_0j2
  · exact n3840_0_0j3
  · exact n3840_0_0j4
  · exact n3840_0_0j5
  · exact n3840_0_0j6
  · exact n3840_0_0j7
  · exact n3840_0_0j8
  · exact n3840_0_0j9
  · exact n3840_0_0j10
private theorem n3841_0_0j0 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t0
private theorem n3841_0_0j1 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t1
private theorem n3841_0_0j2 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t2
private theorem n3841_0_0j3 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t3
private theorem n3841_0_0j5 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t5
private theorem n3841_0_0j6 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3841_0_0v (fun _ => activeSpan126) n3841_0_0t6
private theorem n3841_0_0j7 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t7
private theorem n3841_0_0j8 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t8
private theorem n3841_0_0j9 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3841_0_0v (by simp) n3841_0_0t9
private theorem n3841_0_0j4 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3841_valid endpointValue3842_valid endpointPass3841_4
private theorem n3841_0_0j10 : SpanFeatureComponent (atomOwner ⟨3841,by decide⟩) 126 (⟨55911511,88473600,by decide,by decide⟩ : ℚ) (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3841_valid endpointValue3842_valid endpointPass3841_10
theorem atomReplay3841 : Numerics.SpanFeatureBounds (atomOwner ⟨3841,by decide⟩) (atomSpan ⟨3841,by decide⟩) (atomLeft ⟨3841,by decide⟩) (atomRight ⟨3841,by decide⟩) := by
  have hs : atomSpan ⟨3841,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3841,by decide⟩ = (⟨55911511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3841,by decide⟩ = (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3841_0_0j0
  · exact n3841_0_0j1
  · exact n3841_0_0j2
  · exact n3841_0_0j3
  · exact n3841_0_0j4
  · exact n3841_0_0j5
  · exact n3841_0_0j6
  · exact n3841_0_0j7
  · exact n3841_0_0j8
  · exact n3841_0_0j9
  · exact n3841_0_0j10
private theorem n3842_0_0j0 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t0
private theorem n3842_0_0j1 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t1
private theorem n3842_0_0j2 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t2
private theorem n3842_0_0j3 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t3
private theorem n3842_0_0j5 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t5
private theorem n3842_0_0j6 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3842_0_0v (fun _ => activeSpan126) n3842_0_0t6
private theorem n3842_0_0j7 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t7
private theorem n3842_0_0j8 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t8
private theorem n3842_0_0j9 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3842_0_0v (by simp) n3842_0_0t9
private theorem n3842_0_0j4 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3842_valid endpointValue3843_valid endpointPass3842_4
private theorem n3842_0_0j10 : SpanFeatureComponent (atomOwner ⟨3842,by decide⟩) 126 (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) (⟨132535001,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3842_valid endpointValue3843_valid endpointPass3842_10
theorem atomReplay3842 : Numerics.SpanFeatureBounds (atomOwner ⟨3842,by decide⟩) (atomSpan ⟨3842,by decide⟩) (atomLeft ⟨3842,by decide⟩) (atomRight ⟨3842,by decide⟩) := by
  have hs : atomSpan ⟨3842,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3842,by decide⟩ = (⟨28627126759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3842,by decide⟩ = (⟨132535001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3842_0_0j0
  · exact n3842_0_0j1
  · exact n3842_0_0j2
  · exact n3842_0_0j3
  · exact n3842_0_0j4
  · exact n3842_0_0j5
  · exact n3842_0_0j6
  · exact n3842_0_0j7
  · exact n3842_0_0j8
  · exact n3842_0_0j9
  · exact n3842_0_0j10
private theorem n3843_0_0j0 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t0
private theorem n3843_0_0j1 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t1
private theorem n3843_0_0j2 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t2
private theorem n3843_0_0j3 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t3
private theorem n3843_0_0j5 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t5
private theorem n3843_0_0j6 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3843_0_0v (fun _ => activeSpan126) n3843_0_0t6
private theorem n3843_0_0j7 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t7
private theorem n3843_0_0j8 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t8
private theorem n3843_0_0j9 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3843_0_0v (by simp) n3843_0_0t9
private theorem n3843_0_0j4 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3843_valid endpointValue3844_valid endpointPass3843_4
private theorem n3843_0_0j10 : SpanFeatureComponent (atomOwner ⟨3843,by decide⟩) 126 (⟨132535001,209715200,by decide,by decide⟩ : ℚ) (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3843_valid endpointValue3844_valid endpointPass3843_10
theorem atomReplay3843 : Numerics.SpanFeatureBounds (atomOwner ⟨3843,by decide⟩) (atomSpan ⟨3843,by decide⟩) (atomLeft ⟨3843,by decide⟩) (atomRight ⟨3843,by decide⟩) := by
  have hs : atomSpan ⟨3843,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3843,by decide⟩ = (⟨132535001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3843,by decide⟩ = (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3843_0_0j0
  · exact n3843_0_0j1
  · exact n3843_0_0j2
  · exact n3843_0_0j3
  · exact n3843_0_0j4
  · exact n3843_0_0j5
  · exact n3843_0_0j6
  · exact n3843_0_0j7
  · exact n3843_0_0j8
  · exact n3843_0_0j9
  · exact n3843_0_0j10
private theorem n3844_0_0j0 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t0
private theorem n3844_0_0j1 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t1
private theorem n3844_0_0j2 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t2
private theorem n3844_0_0j3 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t3
private theorem n3844_0_0j5 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t5
private theorem n3844_0_0j6 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3844_0_0v (fun _ => activeSpan126) n3844_0_0t6
private theorem n3844_0_0j7 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t7
private theorem n3844_0_0j8 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t8
private theorem n3844_0_0j9 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3844_0_0v (by simp) n3844_0_0t9
private theorem n3844_0_0j4 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3844_valid endpointValue3845_valid endpointPass3844_4
private theorem n3844_0_0j10 : SpanFeatureComponent (atomOwner ⟨3844,by decide⟩) 126 (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) (⟨447319189,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3844_valid endpointValue3845_valid endpointPass3844_10
theorem atomReplay3844 : Numerics.SpanFeatureBounds (atomOwner ⟨3844,by decide⟩) (atomSpan ⟨3844,by decide⟩) (atomLeft ⟨3844,by decide⟩) (atomRight ⟨3844,by decide⟩) := by
  have hs : atomSpan ⟨3844,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3844,by decide⟩ = (⟨28627993997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3844,by decide⟩ = (⟨447319189,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3844_0_0j0
  · exact n3844_0_0j1
  · exact n3844_0_0j2
  · exact n3844_0_0j3
  · exact n3844_0_0j4
  · exact n3844_0_0j5
  · exact n3844_0_0j6
  · exact n3844_0_0j7
  · exact n3844_0_0j8
  · exact n3844_0_0j9
  · exact n3844_0_0j10
private theorem n3845_0_0j0 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t0
private theorem n3845_0_0j1 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t1
private theorem n3845_0_0j2 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t2
private theorem n3845_0_0j3 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t3
private theorem n3845_0_0j5 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t5
private theorem n3845_0_0j6 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3845_0_0v (fun _ => activeSpan126) n3845_0_0t6
private theorem n3845_0_0j7 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t7
private theorem n3845_0_0j8 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t8
private theorem n3845_0_0j9 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3845_0_0v (by simp) n3845_0_0t9
private theorem n3845_0_0j4 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3845_valid endpointValue3846_valid endpointPass3845_4
private theorem n3845_0_0j10 : SpanFeatureComponent (atomOwner ⟨3845,by decide⟩) 126 (⟨447319189,707788800,by decide,by decide⟩ : ℚ) (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3845_valid endpointValue3846_valid endpointPass3845_10
theorem atomReplay3845 : Numerics.SpanFeatureBounds (atomOwner ⟨3845,by decide⟩) (atomSpan ⟨3845,by decide⟩) (atomLeft ⟨3845,by decide⟩) (atomRight ⟨3845,by decide⟩) := by
  have hs : atomSpan ⟨3845,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3845,by decide⟩ = (⟨447319189,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3845,by decide⟩ = (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3845_0_0j0
  · exact n3845_0_0j1
  · exact n3845_0_0j2
  · exact n3845_0_0j3
  · exact n3845_0_0j4
  · exact n3845_0_0j5
  · exact n3845_0_0j6
  · exact n3845_0_0j7
  · exact n3845_0_0j8
  · exact n3845_0_0j9
  · exact n3845_0_0j10
private theorem n3846_0_0j0 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t0
private theorem n3846_0_0j1 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t1
private theorem n3846_0_0j2 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t2
private theorem n3846_0_0j3 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t3
private theorem n3846_0_0j5 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t5
private theorem n3846_0_0j6 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3846_0_0v (fun _ => activeSpan126) n3846_0_0t6
private theorem n3846_0_0j7 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t7
private theorem n3846_0_0j8 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t8
private theorem n3846_0_0j9 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3846_0_0v (by simp) n3846_0_0t9
private theorem n3846_0_0j4 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3846_valid endpointValue3847_valid endpointPass3846_4
private theorem n3846_0_0j10 : SpanFeatureComponent (atomOwner ⟨3846,by decide⟩) 126 (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3846_valid endpointValue3847_valid endpointPass3846_10
theorem atomReplay3846 : Numerics.SpanFeatureBounds (atomOwner ⟨3846,by decide⟩) (atomSpan ⟨3846,by decide⟩) (atomLeft ⟨3846,by decide⟩) (atomRight ⟨3846,by decide⟩) := by
  have hs : atomSpan ⟨3846,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3846,by decide⟩ = (⟨1060328241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3846,by decide⟩ = (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3846_0_0j0
  · exact n3846_0_0j1
  · exact n3846_0_0j2
  · exact n3846_0_0j3
  · exact n3846_0_0j4
  · exact n3846_0_0j5
  · exact n3846_0_0j6
  · exact n3846_0_0j7
  · exact n3846_0_0j8
  · exact n3846_0_0j9
  · exact n3846_0_0j10
private theorem n3847_0_0j0 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t0
private theorem n3847_0_0j1 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t1
private theorem n3847_0_0j2 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t2
private theorem n3847_0_0j3 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t3
private theorem n3847_0_0j5 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t5
private theorem n3847_0_0j6 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3847_0_0v (fun _ => activeSpan126) n3847_0_0t6
private theorem n3847_0_0j7 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t7
private theorem n3847_0_0j8 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t8
private theorem n3847_0_0j9 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3847_0_0v (by simp) n3847_0_0t9
private theorem n3847_0_0j4 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3847_valid endpointValue3848_valid endpointPass3847_4
private theorem n3847_0_0j10 : SpanFeatureComponent (atomOwner ⟨3847,by decide⟩) 126 (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3847_valid endpointValue3848_valid endpointPass3847_10
theorem atomReplay3847 : Numerics.SpanFeatureBounds (atomOwner ⟨3847,by decide⟩) (atomSpan ⟨3847,by decide⟩) (atomLeft ⟨3847,by decide⟩) (atomRight ⟨3847,by decide⟩) := by
  have hs : atomSpan ⟨3847,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3847,by decide⟩ = (⟨3578662153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3847,by decide⟩ = (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3847_0_0j0
  · exact n3847_0_0j1
  · exact n3847_0_0j2
  · exact n3847_0_0j3
  · exact n3847_0_0j4
  · exact n3847_0_0j5
  · exact n3847_0_0j6
  · exact n3847_0_0j7
  · exact n3847_0_0j8
  · exact n3847_0_0j9
  · exact n3847_0_0j10
private theorem n3848_0_0j0 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t0
private theorem n3848_0_0j1 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t1
private theorem n3848_0_0j2 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t2
private theorem n3848_0_0j3 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t3
private theorem n3848_0_0j5 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t5
private theorem n3848_0_0j6 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3848_0_0v (fun _ => activeSpan126) n3848_0_0t6
private theorem n3848_0_0j7 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t7
private theorem n3848_0_0j8 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t8
private theorem n3848_0_0j9 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3848_0_0v (by simp) n3848_0_0t9
private theorem n3848_0_0j4 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3848_valid endpointValue3849_valid endpointPass3848_4
private theorem n3848_0_0j10 : SpanFeatureComponent (atomOwner ⟨3848,by decide⟩) 126 (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) (⟨258881,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3848_valid endpointValue3849_valid endpointPass3848_10
theorem atomReplay3848 : Numerics.SpanFeatureBounds (atomOwner ⟨3848,by decide⟩) (atomSpan ⟨3848,by decide⟩) (atomLeft ⟨3848,by decide⟩) (atomRight ⟨3848,by decide⟩) := by
  have hs : atomSpan ⟨3848,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3848,by decide⟩ = (⟨28629732241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3848,by decide⟩ = (⟨258881,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3848_0_0j0
  · exact n3848_0_0j1
  · exact n3848_0_0j2
  · exact n3848_0_0j3
  · exact n3848_0_0j4
  · exact n3848_0_0j5
  · exact n3848_0_0j6
  · exact n3848_0_0j7
  · exact n3848_0_0j8
  · exact n3848_0_0j9
  · exact n3848_0_0j10
private theorem n3849_0_0j0 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t0
private theorem n3849_0_0j1 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t1
private theorem n3849_0_0j2 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t2
private theorem n3849_0_0j3 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t3
private theorem n3849_0_0j5 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t5
private theorem n3849_0_0j6 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3849_0_0v (fun _ => activeSpan126) n3849_0_0t6
private theorem n3849_0_0j7 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t7
private theorem n3849_0_0j8 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t8
private theorem n3849_0_0j9 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3849_0_0v (by simp) n3849_0_0t9
private theorem n3849_0_0j4 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3849_valid endpointValue3850_valid endpointPass3849_4
private theorem n3849_0_0j10 : SpanFeatureComponent (atomOwner ⟨3849,by decide⟩) 126 (⟨258881,409600,by decide,by decide⟩ : ℚ) (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3849_valid endpointValue3850_valid endpointPass3849_10
theorem atomReplay3849 : Numerics.SpanFeatureBounds (atomOwner ⟨3849,by decide⟩) (atomSpan ⟨3849,by decide⟩) (atomLeft ⟨3849,by decide⟩) (atomRight ⟨3849,by decide⟩) := by
  have hs : atomSpan ⟨3849,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3849,by decide⟩ = (⟨258881,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3849,by decide⟩ = (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3849_0_0j0
  · exact n3849_0_0j1
  · exact n3849_0_0j2
  · exact n3849_0_0j3
  · exact n3849_0_0j4
  · exact n3849_0_0j5
  · exact n3849_0_0j6
  · exact n3849_0_0j7
  · exact n3849_0_0j8
  · exact n3849_0_0j9
  · exact n3849_0_0j10
private theorem n3850_0_0j0 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t0
private theorem n3850_0_0j1 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t1
private theorem n3850_0_0j2 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t2
private theorem n3850_0_0j3 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t3
private theorem n3850_0_0j5 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t5
private theorem n3850_0_0j6 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3850_0_0v (fun _ => activeSpan126) n3850_0_0t6
private theorem n3850_0_0j7 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t7
private theorem n3850_0_0j8 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t8
private theorem n3850_0_0j9 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3850_0_0v (by simp) n3850_0_0t9
private theorem n3850_0_0j4 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3850_valid endpointValue3851_valid endpointPass3850_4
private theorem n3850_0_0j10 : SpanFeatureComponent (atomOwner ⟨3850,by decide⟩) 126 (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3850_valid endpointValue3851_valid endpointPass3850_10
theorem atomReplay3850 : Numerics.SpanFeatureBounds (atomOwner ⟨3850,by decide⟩) (atomSpan ⟨3850,by decide⟩) (atomLeft ⟨3850,by decide⟩) (atomRight ⟨3850,by decide⟩) := by
  have hs : atomSpan ⟨3850,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3850,by decide⟩ = (⟨28630603151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3850,by decide⟩ = (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3850_0_0j0
  · exact n3850_0_0j1
  · exact n3850_0_0j2
  · exact n3850_0_0j3
  · exact n3850_0_0j4
  · exact n3850_0_0j5
  · exact n3850_0_0j6
  · exact n3850_0_0j7
  · exact n3850_0_0j8
  · exact n3850_0_0j9
  · exact n3850_0_0j10
private theorem n3851_0_0j0 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t0
private theorem n3851_0_0j1 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t1
private theorem n3851_0_0j2 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t2
private theorem n3851_0_0j3 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t3
private theorem n3851_0_0j5 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t5
private theorem n3851_0_0j6 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3851_0_0v (fun _ => activeSpan126) n3851_0_0t6
private theorem n3851_0_0j7 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t7
private theorem n3851_0_0j8 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t8
private theorem n3851_0_0j9 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3851_0_0v (by simp) n3851_0_0t9
private theorem n3851_0_0j4 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3851_valid endpointValue3852_valid endpointPass3851_4
private theorem n3851_0_0j10 : SpanFeatureComponent (atomOwner ⟨3851,by decide⟩) 126 (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3851_valid endpointValue3852_valid endpointPass3851_10
theorem atomReplay3851 : Numerics.SpanFeatureBounds (atomOwner ⟨3851,by decide⟩) (atomSpan ⟨3851,by decide⟩) (atomLeft ⟨3851,by decide⟩) (atomRight ⟨3851,by decide⟩) := by
  have hs : atomSpan ⟨3851,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3851,by decide⟩ = (⟨3578879879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3851,by decide⟩ = (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3851_0_0j0
  · exact n3851_0_0j1
  · exact n3851_0_0j2
  · exact n3851_0_0j3
  · exact n3851_0_0j4
  · exact n3851_0_0j5
  · exact n3851_0_0j6
  · exact n3851_0_0j7
  · exact n3851_0_0j8
  · exact n3851_0_0j9
  · exact n3851_0_0j10
private theorem n3852_0_0j0 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t0
private theorem n3852_0_0j1 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t1
private theorem n3852_0_0j2 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t2
private theorem n3852_0_0j3 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t3
private theorem n3852_0_0j5 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t5
private theorem n3852_0_0j6 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3852_0_0v (fun _ => activeSpan126) n3852_0_0t6
private theorem n3852_0_0j7 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t7
private theorem n3852_0_0j8 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t8
private theorem n3852_0_0j9 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3852_0_0v (by simp) n3852_0_0t9
private theorem n3852_0_0j4 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3852_valid endpointValue3853_valid endpointPass3852_4
private theorem n3852_0_0j10 : SpanFeatureComponent (atomOwner ⟨3852,by decide⟩) 126 (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) (⟨447373619,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3852_valid endpointValue3853_valid endpointPass3852_10
theorem atomReplay3852 : Numerics.SpanFeatureBounds (atomOwner ⟨3852,by decide⟩) (atomSpan ⟨3852,by decide⟩) (atomLeft ⟨3852,by decide⟩) (atomRight ⟨3852,by decide⟩) := by
  have hs : atomSpan ⟨3852,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3852,by decide⟩ = (⟨1060425007,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3852,by decide⟩ = (⟨447373619,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3852_0_0j0
  · exact n3852_0_0j1
  · exact n3852_0_0j2
  · exact n3852_0_0j3
  · exact n3852_0_0j4
  · exact n3852_0_0j5
  · exact n3852_0_0j6
  · exact n3852_0_0j7
  · exact n3852_0_0j8
  · exact n3852_0_0j9
  · exact n3852_0_0j10
private theorem n3853_0_0j0 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t0
private theorem n3853_0_0j1 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t1
private theorem n3853_0_0j2 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t2
private theorem n3853_0_0j3 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t3
private theorem n3853_0_0j5 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t5
private theorem n3853_0_0j6 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3853_0_0v (fun _ => activeSpan126) n3853_0_0t6
private theorem n3853_0_0j7 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t7
private theorem n3853_0_0j8 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t8
private theorem n3853_0_0j9 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3853_0_0v (by simp) n3853_0_0t9
private theorem n3853_0_0j4 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3853_valid endpointValue3854_valid endpointPass3853_4
private theorem n3853_0_0j10 : SpanFeatureComponent (atomOwner ⟨3853,by decide⟩) 126 (⟨447373619,707788800,by decide,by decide⟩ : ℚ) (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3853_valid endpointValue3854_valid endpointPass3853_10
theorem atomReplay3853 : Numerics.SpanFeatureBounds (atomOwner ⟨3853,by decide⟩) (atomSpan ⟨3853,by decide⟩) (atomLeft ⟨3853,by decide⟩) (atomRight ⟨3853,by decide⟩) := by
  have hs : atomSpan ⟨3853,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3853,by decide⟩ = (⟨447373619,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3853,by decide⟩ = (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3853_0_0j0
  · exact n3853_0_0j1
  · exact n3853_0_0j2
  · exact n3853_0_0j3
  · exact n3853_0_0j4
  · exact n3853_0_0j5
  · exact n3853_0_0j6
  · exact n3853_0_0j7
  · exact n3853_0_0j8
  · exact n3853_0_0j9
  · exact n3853_0_0j10
private theorem n3854_0_0j0 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t0
private theorem n3854_0_0j1 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t1
private theorem n3854_0_0j2 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t2
private theorem n3854_0_0j3 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t3
private theorem n3854_0_0j5 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t5
private theorem n3854_0_0j6 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3854_0_0v (fun _ => activeSpan126) n3854_0_0t6
private theorem n3854_0_0j7 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t7
private theorem n3854_0_0j8 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t8
private theorem n3854_0_0j9 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3854_0_0v (by simp) n3854_0_0t9
private theorem n3854_0_0j4 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3854_valid endpointValue3855_valid endpointPass3854_4
private theorem n3854_0_0j10 : SpanFeatureComponent (atomOwner ⟨3854,by decide⟩) 126 (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) (⟨132559191,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3854_valid endpointValue3855_valid endpointPass3854_10
theorem atomReplay3854 : Numerics.SpanFeatureBounds (atomOwner ⟨3854,by decide⟩) (atomSpan ⟨3854,by decide⟩) (atomLeft ⟨3854,by decide⟩) (atomRight ⟨3854,by decide⟩) := by
  have hs : atomSpan ⟨3854,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3854,by decide⟩ = (⟨28632348307,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3854,by decide⟩ = (⟨132559191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3854_0_0j0
  · exact n3854_0_0j1
  · exact n3854_0_0j2
  · exact n3854_0_0j3
  · exact n3854_0_0j4
  · exact n3854_0_0j5
  · exact n3854_0_0j6
  · exact n3854_0_0j7
  · exact n3854_0_0j8
  · exact n3854_0_0j9
  · exact n3854_0_0j10
private theorem n3855_0_0j0 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t0
private theorem n3855_0_0j1 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t1
private theorem n3855_0_0j2 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t2
private theorem n3855_0_0j3 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t3
private theorem n3855_0_0j5 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t5
private theorem n3855_0_0j6 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3855_0_0v (fun _ => activeSpan126) n3855_0_0t6
private theorem n3855_0_0j7 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t7
private theorem n3855_0_0j8 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t8
private theorem n3855_0_0j9 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3855_0_0v (by simp) n3855_0_0t9
private theorem n3855_0_0j4 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3855_valid endpointValue3856_valid endpointPass3855_4
private theorem n3855_0_0j10 : SpanFeatureComponent (atomOwner ⟨3855,by decide⟩) 126 (⟨132559191,209715200,by decide,by decide⟩ : ℚ) (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3855_valid endpointValue3856_valid endpointPass3855_10
theorem atomReplay3855 : Numerics.SpanFeatureBounds (atomOwner ⟨3855,by decide⟩) (atomSpan ⟨3855,by decide⟩) (atomLeft ⟨3855,by decide⟩) (atomRight ⟨3855,by decide⟩) := by
  have hs : atomSpan ⟨3855,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3855,by decide⟩ = (⟨132559191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3855,by decide⟩ = (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3855_0_0j0
  · exact n3855_0_0j1
  · exact n3855_0_0j2
  · exact n3855_0_0j3
  · exact n3855_0_0j4
  · exact n3855_0_0j5
  · exact n3855_0_0j6
  · exact n3855_0_0j7
  · exact n3855_0_0j8
  · exact n3855_0_0j9
  · exact n3855_0_0j10
private theorem n3856_0_0j0 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t0
private theorem n3856_0_0j1 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t1
private theorem n3856_0_0j2 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t2
private theorem n3856_0_0j3 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t3
private theorem n3856_0_0j5 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t5
private theorem n3856_0_0j6 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3856_0_0v (fun _ => activeSpan126) n3856_0_0t6
private theorem n3856_0_0j7 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t7
private theorem n3856_0_0j8 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t8
private theorem n3856_0_0j9 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3856_0_0v (by simp) n3856_0_0t9
private theorem n3856_0_0j4 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3856_valid endpointValue3857_valid endpointPass3856_4
private theorem n3856_0_0j10 : SpanFeatureComponent (atomOwner ⟨3856,by decide⟩) 126 (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) (⟨55925117,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3856_valid endpointValue3857_valid endpointPass3856_10
theorem atomReplay3856 : Numerics.SpanFeatureBounds (atomOwner ⟨3856,by decide⟩) (atomSpan ⟨3856,by decide⟩) (atomLeft ⟨3856,by decide⟩) (atomRight ⟨3856,by decide⟩) := by
  have hs : atomSpan ⟨3856,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3856,by decide⟩ = (⟨28633222457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3856,by decide⟩ = (⟨55925117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3856_0_0j0
  · exact n3856_0_0j1
  · exact n3856_0_0j2
  · exact n3856_0_0j3
  · exact n3856_0_0j4
  · exact n3856_0_0j5
  · exact n3856_0_0j6
  · exact n3856_0_0j7
  · exact n3856_0_0j8
  · exact n3856_0_0j9
  · exact n3856_0_0j10
private theorem n3857_0_0j0 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t0
private theorem n3857_0_0j1 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t1
private theorem n3857_0_0j2 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t2
private theorem n3857_0_0j3 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t3
private theorem n3857_0_0j5 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t5
private theorem n3857_0_0j6 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3857_0_0v (fun _ => activeSpan126) n3857_0_0t6
private theorem n3857_0_0j7 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t7
private theorem n3857_0_0j8 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t8
private theorem n3857_0_0j9 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3857_0_0v (by simp) n3857_0_0t9
private theorem n3857_0_0j4 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3857_valid endpointValue3858_valid endpointPass3857_4
private theorem n3857_0_0j10 : SpanFeatureComponent (atomOwner ⟨3857,by decide⟩) 126 (⟨55925117,88473600,by decide,by decide⟩ : ℚ) (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3857_valid endpointValue3858_valid endpointPass3857_10
theorem atomReplay3857 : Numerics.SpanFeatureBounds (atomOwner ⟨3857,by decide⟩) (atomSpan ⟨3857,by decide⟩) (atomLeft ⟨3857,by decide⟩) (atomRight ⟨3857,by decide⟩) := by
  have hs : atomSpan ⟨3857,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3857,by decide⟩ = (⟨55925117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3857,by decide⟩ = (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3857_0_0j0
  · exact n3857_0_0j1
  · exact n3857_0_0j2
  · exact n3857_0_0j3
  · exact n3857_0_0j4
  · exact n3857_0_0j5
  · exact n3857_0_0j6
  · exact n3857_0_0j7
  · exact n3857_0_0j8
  · exact n3857_0_0j9
  · exact n3857_0_0j10
private theorem n3858_0_0j0 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t0
private theorem n3858_0_0j1 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t1
private theorem n3858_0_0j2 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t2
private theorem n3858_0_0j3 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t3
private theorem n3858_0_0j5 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t5
private theorem n3858_0_0j6 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3858_0_0v (fun _ => activeSpan126) n3858_0_0t6
private theorem n3858_0_0j7 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t7
private theorem n3858_0_0j8 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t8
private theorem n3858_0_0j9 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3858_0_0v (by simp) n3858_0_0t9
private theorem n3858_0_0j4 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3858_valid endpointValue3859_valid endpointPass3858_4
private theorem n3858_0_0j10 : SpanFeatureComponent (atomOwner ⟨3858,by decide⟩) 126 (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3858_valid endpointValue3859_valid endpointPass3858_10
theorem atomReplay3858 : Numerics.SpanFeatureBounds (atomOwner ⟨3858,by decide⟩) (atomSpan ⟨3858,by decide⟩) (atomLeft ⟨3858,by decide⟩) (atomRight ⟨3858,by decide⟩) := by
  have hs : atomSpan ⟨3858,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3858,by decide⟩ = (⟨1060522133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3858,by decide⟩ = (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3858_0_0j0
  · exact n3858_0_0j1
  · exact n3858_0_0j2
  · exact n3858_0_0j3
  · exact n3858_0_0j4
  · exact n3858_0_0j5
  · exact n3858_0_0j6
  · exact n3858_0_0j7
  · exact n3858_0_0j8
  · exact n3858_0_0j9
  · exact n3858_0_0j10
private theorem n3859_0_0j0 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t0
private theorem n3859_0_0j1 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t1
private theorem n3859_0_0j2 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t2
private theorem n3859_0_0j3 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t3
private theorem n3859_0_0j5 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t5
private theorem n3859_0_0j6 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3859_0_0v (fun _ => activeSpan126) n3859_0_0t6
private theorem n3859_0_0j7 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t7
private theorem n3859_0_0j8 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t8
private theorem n3859_0_0j9 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3859_0_0v (by simp) n3859_0_0t9
private theorem n3859_0_0j4 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3859_valid endpointValue3860_valid endpointPass3859_4
private theorem n3859_0_0j10 : SpanFeatureComponent (atomOwner ⟨3859,by decide⟩) 126 (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3859_valid endpointValue3860_valid endpointPass3859_10
theorem atomReplay3859 : Numerics.SpanFeatureBounds (atomOwner ⟨3859,by decide⟩) (atomSpan ⟨3859,by decide⟩) (atomLeft ⟨3859,by decide⟩) (atomRight ⟨3859,by decide⟩) := by
  have hs : atomSpan ⟨3859,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3859,by decide⟩ = (⟨3579316939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3859,by decide⟩ = (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3859_0_0j0
  · exact n3859_0_0j1
  · exact n3859_0_0j2
  · exact n3859_0_0j3
  · exact n3859_0_0j4
  · exact n3859_0_0j5
  · exact n3859_0_0j6
  · exact n3859_0_0j7
  · exact n3859_0_0j8
  · exact n3859_0_0j9
  · exact n3859_0_0j10
private theorem n3860_0_0j0 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t0
private theorem n3860_0_0j1 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t1
private theorem n3860_0_0j2 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t2
private theorem n3860_0_0j3 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t3
private theorem n3860_0_0j5 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t5
private theorem n3860_0_0j6 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3860_0_0v (fun _ => activeSpan126) n3860_0_0t6
private theorem n3860_0_0j7 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t7
private theorem n3860_0_0j8 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t8
private theorem n3860_0_0j9 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3860_0_0v (by simp) n3860_0_0t9
private theorem n3860_0_0j4 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3860_valid endpointValue3861_valid endpointPass3860_4
private theorem n3860_0_0j10 : SpanFeatureComponent (atomOwner ⟨3860,by decide⟩) 126 (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) (⟨16571419,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3860_valid endpointValue3861_valid endpointPass3860_10
theorem atomReplay3860 : Numerics.SpanFeatureBounds (atomOwner ⟨3860,by decide⟩) (atomSpan ⟨3860,by decide⟩) (atomLeft ⟨3860,by decide⟩) (atomRight ⟨3860,by decide⟩) := by
  have hs : atomSpan ⟨3860,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3860,by decide⟩ = (⟨28634973661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3860,by decide⟩ = (⟨16571419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3860_0_0j0
  · exact n3860_0_0j1
  · exact n3860_0_0j2
  · exact n3860_0_0j3
  · exact n3860_0_0j4
  · exact n3860_0_0j5
  · exact n3860_0_0j6
  · exact n3860_0_0j7
  · exact n3860_0_0j8
  · exact n3860_0_0j9
  · exact n3860_0_0j10
private theorem n3861_0_0j0 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t0
private theorem n3861_0_0j1 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t1
private theorem n3861_0_0j2 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t2
private theorem n3861_0_0j3 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t3
private theorem n3861_0_0j5 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t5
private theorem n3861_0_0j6 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3861_0_0v (fun _ => activeSpan126) n3861_0_0t6
private theorem n3861_0_0j7 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t7
private theorem n3861_0_0j8 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t8
private theorem n3861_0_0j9 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3861_0_0v (by simp) n3861_0_0t9
private theorem n3861_0_0j4 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3861_valid endpointValue3862_valid endpointPass3861_4
private theorem n3861_0_0j10 : SpanFeatureComponent (atomOwner ⟨3861,by decide⟩) 126 (⟨16571419,26214400,by decide,by decide⟩ : ℚ) (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3861_valid endpointValue3862_valid endpointPass3861_10
theorem atomReplay3861 : Numerics.SpanFeatureBounds (atomOwner ⟨3861,by decide⟩) (atomSpan ⟨3861,by decide⟩) (atomLeft ⟨3861,by decide⟩) (atomRight ⟨3861,by decide⟩) := by
  have hs : atomSpan ⟨3861,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3861,by decide⟩ = (⟨16571419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3861,by decide⟩ = (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3861_0_0j0
  · exact n3861_0_0j1
  · exact n3861_0_0j2
  · exact n3861_0_0j3
  · exact n3861_0_0j4
  · exact n3861_0_0j5
  · exact n3861_0_0j6
  · exact n3861_0_0j7
  · exact n3861_0_0j8
  · exact n3861_0_0j9
  · exact n3861_0_0j10
private theorem n3862_0_0j0 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t0
private theorem n3862_0_0j1 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t1
private theorem n3862_0_0j2 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t2
private theorem n3862_0_0j3 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t3
private theorem n3862_0_0j5 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t5
private theorem n3862_0_0j6 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3862_0_0v (fun _ => activeSpan126) n3862_0_0t6
private theorem n3862_0_0j7 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t7
private theorem n3862_0_0j8 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t8
private theorem n3862_0_0j9 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3862_0_0v (by simp) n3862_0_0t9
private theorem n3862_0_0j4 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3862_valid endpointValue3863_valid endpointPass3862_4
private theorem n3862_0_0j10 : SpanFeatureComponent (atomOwner ⟨3862,by decide⟩) 126 (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3862_valid endpointValue3863_valid endpointPass3862_10
theorem atomReplay3862 : Numerics.SpanFeatureBounds (atomOwner ⟨3862,by decide⟩) (atomSpan ⟨3862,by decide⟩) (atomLeft ⟨3862,by decide⟩) (atomRight ⟨3862,by decide⟩) := by
  have hs : atomSpan ⟨3862,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3862,by decide⟩ = (⟨28635850619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3862,by decide⟩ = (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3862_0_0j0
  · exact n3862_0_0j1
  · exact n3862_0_0j2
  · exact n3862_0_0j3
  · exact n3862_0_0j4
  · exact n3862_0_0j5
  · exact n3862_0_0j6
  · exact n3862_0_0j7
  · exact n3862_0_0j8
  · exact n3862_0_0j9
  · exact n3862_0_0j10
private theorem n3863_0_0j0 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t0
private theorem n3863_0_0j1 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t1
private theorem n3863_0_0j2 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t2
private theorem n3863_0_0j3 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t3
private theorem n3863_0_0j5 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t5
private theorem n3863_0_0j6 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3863_0_0v (fun _ => activeSpan126) n3863_0_0t6
private theorem n3863_0_0j7 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t7
private theorem n3863_0_0j8 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t8
private theorem n3863_0_0j9 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3863_0_0v (by simp) n3863_0_0t9
private theorem n3863_0_0j4 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3863_valid endpointValue3864_valid endpointPass3863_4
private theorem n3863_0_0j10 : SpanFeatureComponent (atomOwner ⟨3863,by decide⟩) 126 (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3863_valid endpointValue3864_valid endpointPass3863_10
theorem atomReplay3863 : Numerics.SpanFeatureBounds (atomOwner ⟨3863,by decide⟩) (atomSpan ⟨3863,by decide⟩) (atomLeft ⟨3863,by decide⟩) (atomRight ⟨3863,by decide⟩) := by
  have hs : atomSpan ⟨3863,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3863,by decide⟩ = (⟨3579536177,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3863,by decide⟩ = (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3863_0_0j0
  · exact n3863_0_0j1
  · exact n3863_0_0j2
  · exact n3863_0_0j3
  · exact n3863_0_0j4
  · exact n3863_0_0j5
  · exact n3863_0_0j6
  · exact n3863_0_0j7
  · exact n3863_0_0j8
  · exact n3863_0_0j9
  · exact n3863_0_0j10
private theorem n3864_0_0j0 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t0
private theorem n3864_0_0j1 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t1
private theorem n3864_0_0j2 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t2
private theorem n3864_0_0j3 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t3
private theorem n3864_0_0j5 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t5
private theorem n3864_0_0j6 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3864_0_0v (fun _ => activeSpan126) n3864_0_0t6
private theorem n3864_0_0j7 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t7
private theorem n3864_0_0j8 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t8
private theorem n3864_0_0j9 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3864_0_0v (by simp) n3864_0_0t9
private theorem n3864_0_0j4 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3864_valid endpointValue3865_valid endpointPass3864_4
private theorem n3864_0_0j10 : SpanFeatureComponent (atomOwner ⟨3864,by decide⟩) 126 (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) (⟨873937,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3864_valid endpointValue3865_valid endpointPass3864_10
theorem atomReplay3864 : Numerics.SpanFeatureBounds (atomOwner ⟨3864,by decide⟩) (atomSpan ⟨3864,by decide⟩) (atomLeft ⟨3864,by decide⟩) (atomRight ⟨3864,by decide⟩) := by
  have hs : atomSpan ⟨3864,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3864,by decide⟩ = (⟨1060619571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3864,by decide⟩ = (⟨873937,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3864_0_0j0
  · exact n3864_0_0j1
  · exact n3864_0_0j2
  · exact n3864_0_0j3
  · exact n3864_0_0j4
  · exact n3864_0_0j5
  · exact n3864_0_0j6
  · exact n3864_0_0j7
  · exact n3864_0_0j8
  · exact n3864_0_0j9
  · exact n3864_0_0j10
private theorem n3865_0_0j0 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t0
private theorem n3865_0_0j1 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t1
private theorem n3865_0_0j2 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t2
private theorem n3865_0_0j3 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t3
private theorem n3865_0_0j5 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t5
private theorem n3865_0_0j6 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3865_0_0v (fun _ => activeSpan126) n3865_0_0t6
private theorem n3865_0_0j7 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t7
private theorem n3865_0_0j8 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t8
private theorem n3865_0_0j9 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3865_0_0v (by simp) n3865_0_0t9
private theorem n3865_0_0j4 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3865_valid endpointValue3866_valid endpointPass3865_4
private theorem n3865_0_0j10 : SpanFeatureComponent (atomOwner ⟨3865,by decide⟩) 126 (⟨873937,1382400,by decide,by decide⟩ : ℚ) (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3865_valid endpointValue3866_valid endpointPass3865_10
theorem atomReplay3865 : Numerics.SpanFeatureBounds (atomOwner ⟨3865,by decide⟩) (atomSpan ⟨3865,by decide⟩) (atomLeft ⟨3865,by decide⟩) (atomRight ⟨3865,by decide⟩) := by
  have hs : atomSpan ⟨3865,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3865,by decide⟩ = (⟨873937,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3865,by decide⟩ = (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3865_0_0j0
  · exact n3865_0_0j1
  · exact n3865_0_0j2
  · exact n3865_0_0j3
  · exact n3865_0_0j4
  · exact n3865_0_0j5
  · exact n3865_0_0j6
  · exact n3865_0_0j7
  · exact n3865_0_0j8
  · exact n3865_0_0j9
  · exact n3865_0_0j10
private theorem n3866_0_0j0 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t0
private theorem n3866_0_0j1 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t1
private theorem n3866_0_0j2 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t2
private theorem n3866_0_0j3 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t3
private theorem n3866_0_0j5 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t5
private theorem n3866_0_0j6 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3866_0_0v (fun _ => activeSpan126) n3866_0_0t6
private theorem n3866_0_0j7 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t7
private theorem n3866_0_0j8 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t8
private theorem n3866_0_0j9 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3866_0_0v (by simp) n3866_0_0t9
private theorem n3866_0_0j4 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3866_valid endpointValue3867_valid endpointPass3866_4
private theorem n3866_0_0j10 : SpanFeatureComponent (atomOwner ⟨3866,by decide⟩) 126 (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) (⟨132583549,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3866_valid endpointValue3867_valid endpointPass3866_10
theorem atomReplay3866 : Numerics.SpanFeatureBounds (atomOwner ⟨3866,by decide⟩) (atomSpan ⟨3866,by decide⟩) (atomLeft ⟨3866,by decide⟩) (atomRight ⟨3866,by decide⟩) := by
  have hs : atomSpan ⟨3866,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3866,by decide⟩ = (⟨28637607007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3866,by decide⟩ = (⟨132583549,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3866_0_0j0
  · exact n3866_0_0j1
  · exact n3866_0_0j2
  · exact n3866_0_0j3
  · exact n3866_0_0j4
  · exact n3866_0_0j5
  · exact n3866_0_0j6
  · exact n3866_0_0j7
  · exact n3866_0_0j8
  · exact n3866_0_0j9
  · exact n3866_0_0j10
private theorem n3867_0_0j0 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t0
private theorem n3867_0_0j1 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t1
private theorem n3867_0_0j2 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t2
private theorem n3867_0_0j3 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t3
private theorem n3867_0_0j5 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t5
private theorem n3867_0_0j6 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3867_0_0v (fun _ => activeSpan126) n3867_0_0t6
private theorem n3867_0_0j7 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t7
private theorem n3867_0_0j8 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t8
private theorem n3867_0_0j9 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3867_0_0v (by simp) n3867_0_0t9
private theorem n3867_0_0j4 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3867_valid endpointValue3868_valid endpointPass3867_4
private theorem n3867_0_0j10 : SpanFeatureComponent (atomOwner ⟨3867,by decide⟩) 126 (⟨132583549,209715200,by decide,by decide⟩ : ℚ) (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3867_valid endpointValue3868_valid endpointPass3867_10
theorem atomReplay3867 : Numerics.SpanFeatureBounds (atomOwner ⟨3867,by decide⟩) (atomSpan ⟨3867,by decide⟩) (atomLeft ⟨3867,by decide⟩) (atomRight ⟨3867,by decide⟩) := by
  have hs : atomSpan ⟨3867,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3867,by decide⟩ = (⟨132583549,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3867,by decide⟩ = (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3867_0_0j0
  · exact n3867_0_0j1
  · exact n3867_0_0j2
  · exact n3867_0_0j3
  · exact n3867_0_0j4
  · exact n3867_0_0j5
  · exact n3867_0_0j6
  · exact n3867_0_0j7
  · exact n3867_0_0j8
  · exact n3867_0_0j9
  · exact n3867_0_0j10
private theorem n3868_0_0j0 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t0
private theorem n3868_0_0j1 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t1
private theorem n3868_0_0j2 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t2
private theorem n3868_0_0j3 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t3
private theorem n3868_0_0j5 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t5
private theorem n3868_0_0j6 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3868_0_0v (fun _ => activeSpan126) n3868_0_0t6
private theorem n3868_0_0j7 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t7
private theorem n3868_0_0j8 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t8
private theorem n3868_0_0j9 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3868_0_0v (by simp) n3868_0_0t9
private theorem n3868_0_0j4 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3868_valid endpointValue3869_valid endpointPass3868_4
private theorem n3868_0_0j10 : SpanFeatureComponent (atomOwner ⟨3868,by decide⟩) 126 (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) (⟨447483223,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3868_valid endpointValue3869_valid endpointPass3868_10
theorem atomReplay3868 : Numerics.SpanFeatureBounds (atomOwner ⟨3868,by decide⟩) (atomSpan ⟨3868,by decide⟩) (atomLeft ⟨3868,by decide⟩) (atomRight ⟨3868,by decide⟩) := by
  have hs : atomSpan ⟨3868,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3868,by decide⟩ = (⟨28638486341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3868,by decide⟩ = (⟨447483223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3868_0_0j0
  · exact n3868_0_0j1
  · exact n3868_0_0j2
  · exact n3868_0_0j3
  · exact n3868_0_0j4
  · exact n3868_0_0j5
  · exact n3868_0_0j6
  · exact n3868_0_0j7
  · exact n3868_0_0j8
  · exact n3868_0_0j9
  · exact n3868_0_0j10
private theorem n3869_0_0j0 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t0
private theorem n3869_0_0j1 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t1
private theorem n3869_0_0j2 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t2
private theorem n3869_0_0j3 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t3
private theorem n3869_0_0j5 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t5
private theorem n3869_0_0j6 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3869_0_0v (fun _ => activeSpan126) n3869_0_0t6
private theorem n3869_0_0j7 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t7
private theorem n3869_0_0j8 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t8
private theorem n3869_0_0j9 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3869_0_0v (by simp) n3869_0_0t9
private theorem n3869_0_0j4 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3869_valid endpointValue3870_valid endpointPass3869_4
private theorem n3869_0_0j10 : SpanFeatureComponent (atomOwner ⟨3869,by decide⟩) 126 (⟨447483223,707788800,by decide,by decide⟩ : ℚ) (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3869_valid endpointValue3870_valid endpointPass3869_10
theorem atomReplay3869 : Numerics.SpanFeatureBounds (atomOwner ⟨3869,by decide⟩) (atomSpan ⟨3869,by decide⟩) (atomLeft ⟨3869,by decide⟩) (atomRight ⟨3869,by decide⟩) := by
  have hs : atomSpan ⟨3869,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3869,by decide⟩ = (⟨447483223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3869,by decide⟩ = (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3869_0_0j0
  · exact n3869_0_0j1
  · exact n3869_0_0j2
  · exact n3869_0_0j3
  · exact n3869_0_0j4
  · exact n3869_0_0j5
  · exact n3869_0_0j6
  · exact n3869_0_0j7
  · exact n3869_0_0j8
  · exact n3869_0_0j9
  · exact n3869_0_0j10
private theorem n3870_0_0j0 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t0
private theorem n3870_0_0j1 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t1
private theorem n3870_0_0j2 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t2
private theorem n3870_0_0j3 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t3
private theorem n3870_0_0j5 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t5
private theorem n3870_0_0j6 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3870_0_0v (fun _ => activeSpan126) n3870_0_0t6
private theorem n3870_0_0j7 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t7
private theorem n3870_0_0j8 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t8
private theorem n3870_0_0j9 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3870_0_0v (by simp) n3870_0_0t9
private theorem n3870_0_0j4 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3870_valid endpointValue3871_valid endpointPass3870_4
private theorem n3870_0_0j10 : SpanFeatureComponent (atomOwner ⟨3870,by decide⟩) 126 (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3870_valid endpointValue3871_valid endpointPass3870_10
theorem atomReplay3870 : Numerics.SpanFeatureBounds (atomOwner ⟨3870,by decide⟩) (atomSpan ⟨3870,by decide⟩) (atomLeft ⟨3870,by decide⟩) (atomRight ⟨3870,by decide⟩) := by
  have hs : atomSpan ⟨3870,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3870,by decide⟩ = (⟨1060717273,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3870,by decide⟩ = (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3870_0_0j0
  · exact n3870_0_0j1
  · exact n3870_0_0j2
  · exact n3870_0_0j3
  · exact n3870_0_0j4
  · exact n3870_0_0j5
  · exact n3870_0_0j6
  · exact n3870_0_0j7
  · exact n3870_0_0j8
  · exact n3870_0_0j9
  · exact n3870_0_0j10
private theorem n3871_0_0j0 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t0
private theorem n3871_0_0j1 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t1
private theorem n3871_0_0j2 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t2
private theorem n3871_0_0j3 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t3
private theorem n3871_0_0j5 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t5
private theorem n3871_0_0j6 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3871_0_0v (fun _ => activeSpan126) n3871_0_0t6
private theorem n3871_0_0j7 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t7
private theorem n3871_0_0j8 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t8
private theorem n3871_0_0j9 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3871_0_0v (by simp) n3871_0_0t9
private theorem n3871_0_0j4 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3871_valid endpointValue3872_valid endpointPass3871_4
private theorem n3871_0_0j10 : SpanFeatureComponent (atomOwner ⟨3871,by decide⟩) 126 (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3871_valid endpointValue3872_valid endpointPass3871_10
theorem atomReplay3871 : Numerics.SpanFeatureBounds (atomOwner ⟨3871,by decide⟩) (atomSpan ⟨3871,by decide⟩) (atomLeft ⟨3871,by decide⟩) (atomRight ⟨3871,by decide⟩) := by
  have hs : atomSpan ⟨3871,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3871,by decide⟩ = (⟨3579975829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3871,by decide⟩ = (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3871_0_0j0
  · exact n3871_0_0j1
  · exact n3871_0_0j2
  · exact n3871_0_0j3
  · exact n3871_0_0j4
  · exact n3871_0_0j5
  · exact n3871_0_0j6
  · exact n3871_0_0j7
  · exact n3871_0_0j8
  · exact n3871_0_0j9
  · exact n3871_0_0j10

theorem replayPart120 : CoversIndices AtomReplayed 3840 3872 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3840 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3840
  · intro h
    exact atomReplay3841
  · intro h
    exact atomReplay3842
  · intro h
    exact atomReplay3843
  · intro h
    exact atomReplay3844
  · intro h
    exact atomReplay3845
  · intro h
    exact atomReplay3846
  · intro h
    exact atomReplay3847
  · intro h
    exact atomReplay3848
  · intro h
    exact atomReplay3849
  · intro h
    exact atomReplay3850
  · intro h
    exact atomReplay3851
  · intro h
    exact atomReplay3852
  · intro h
    exact atomReplay3853
  · intro h
    exact atomReplay3854
  · intro h
    exact atomReplay3855
  · intro h
    exact atomReplay3856
  · intro h
    exact atomReplay3857
  · intro h
    exact atomReplay3858
  · intro h
    exact atomReplay3859
  · intro h
    exact atomReplay3860
  · intro h
    exact atomReplay3861
  · intro h
    exact atomReplay3862
  · intro h
    exact atomReplay3863
  · intro h
    exact atomReplay3864
  · intro h
    exact atomReplay3865
  · intro h
    exact atomReplay3866
  · intro h
    exact atomReplay3867
  · intro h
    exact atomReplay3868
  · intro h
    exact atomReplay3869
  · intro h
    exact atomReplay3870
  · intro h
    exact atomReplay3871
end Frankl.CertificateFeature
