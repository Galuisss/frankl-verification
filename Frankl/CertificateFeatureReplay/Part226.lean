import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part226
import Frankl.CertificateFeatureReplay.Part224
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7232_0_0j0 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t0
private theorem n7232_0_0j1 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t1
private theorem n7232_0_0j2 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t2
private theorem n7232_0_0j3 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t3
private theorem n7232_0_0j5 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t5
private theorem n7232_0_0j6 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7232_0_0v (fun _ => activeSpan131) n7232_0_0t6
private theorem n7232_0_0j7 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t7
private theorem n7232_0_0j8 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t8
private theorem n7232_0_0j9 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7232_0_0v (by simp) n7232_0_0t9
private theorem n7232_0_0j4 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7232_valid endpointValue7233_valid endpointPass7232_4
private theorem n7232_0_0j10 : SpanFeatureComponent (atomOwner ⟨7232,by decide⟩) 131 (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) (⟨138179319,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7232_valid endpointValue7233_valid endpointPass7232_10
theorem atomReplay7232 : Numerics.SpanFeatureBounds (atomOwner ⟨7232,by decide⟩) (atomSpan ⟨7232,by decide⟩) (atomLeft ⟨7232,by decide⟩) (atomRight ⟨7232,by decide⟩) := by
  have hs : atomSpan ⟨7232,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7232,by decide⟩ = (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7232,by decide⟩ = (⟨138179319,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7232_0_0j0
  · exact n7232_0_0j1
  · exact n7232_0_0j2
  · exact n7232_0_0j3
  · exact n7232_0_0j4
  · exact n7232_0_0j5
  · exact n7232_0_0j6
  · exact n7232_0_0j7
  · exact n7232_0_0j8
  · exact n7232_0_0j9
  · exact n7232_0_0j10
private theorem n7233_0_0j0 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t0
private theorem n7233_0_0j1 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t1
private theorem n7233_0_0j2 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t2
private theorem n7233_0_0j3 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t3
private theorem n7233_0_0j5 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t5
private theorem n7233_0_0j6 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7233_0_0v (fun _ => activeSpan131) n7233_0_0t6
private theorem n7233_0_0j7 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t7
private theorem n7233_0_0j8 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t8
private theorem n7233_0_0j9 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7233_0_0v (by simp) n7233_0_0t9
private theorem n7233_0_0j4 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7233_valid endpointValue7234_valid endpointPass7233_4
private theorem n7233_0_0j10 : SpanFeatureComponent (atomOwner ⟨7233,by decide⟩) 131 (⟨138179319,209715200,by decide,by decide⟩ : ℚ) (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7233_valid endpointValue7234_valid endpointPass7233_10
theorem atomReplay7233 : Numerics.SpanFeatureBounds (atomOwner ⟨7233,by decide⟩) (atomSpan ⟨7233,by decide⟩) (atomLeft ⟨7233,by decide⟩) (atomRight ⟨7233,by decide⟩) := by
  have hs : atomSpan ⟨7233,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7233,by decide⟩ = (⟨138179319,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7233,by decide⟩ = (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7233_0_0j0
  · exact n7233_0_0j1
  · exact n7233_0_0j2
  · exact n7233_0_0j3
  · exact n7233_0_0j4
  · exact n7233_0_0j5
  · exact n7233_0_0j6
  · exact n7233_0_0j7
  · exact n7233_0_0j8
  · exact n7233_0_0j9
  · exact n7233_0_0j10
private theorem n7234_0_0j0 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t0
private theorem n7234_0_0j1 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t1
private theorem n7234_0_0j2 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t2
private theorem n7234_0_0j3 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t3
private theorem n7234_0_0j5 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t5
private theorem n7234_0_0j6 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7234_0_0v (fun _ => activeSpan131) n7234_0_0t6
private theorem n7234_0_0j7 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t7
private theorem n7234_0_0j8 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t8
private theorem n7234_0_0j9 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7234_0_0v (by simp) n7234_0_0t9
private theorem n7234_0_0j4 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7234_valid endpointValue7235_valid endpointPass7234_4
private theorem n7234_0_0j10 : SpanFeatureComponent (atomOwner ⟨7234,by decide⟩) 131 (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) (⟨58295861,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7234_valid endpointValue7235_valid endpointPass7234_10
theorem atomReplay7234 : Numerics.SpanFeatureBounds (atomOwner ⟨7234,by decide⟩) (atomSpan ⟨7234,by decide⟩) (atomLeft ⟨7234,by decide⟩) (atomRight ⟨7234,by decide⟩) := by
  have hs : atomSpan ⟨7234,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7234,by decide⟩ = (⟨29847107321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7234,by decide⟩ = (⟨58295861,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7234_0_0j0
  · exact n7234_0_0j1
  · exact n7234_0_0j2
  · exact n7234_0_0j3
  · exact n7234_0_0j4
  · exact n7234_0_0j5
  · exact n7234_0_0j6
  · exact n7234_0_0j7
  · exact n7234_0_0j8
  · exact n7234_0_0j9
  · exact n7234_0_0j10
private theorem n7235_0_0j0 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t0
private theorem n7235_0_0j1 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t1
private theorem n7235_0_0j2 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t2
private theorem n7235_0_0j3 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t3
private theorem n7235_0_0j5 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t5
private theorem n7235_0_0j6 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7235_0_0v (fun _ => activeSpan131) n7235_0_0t6
private theorem n7235_0_0j7 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t7
private theorem n7235_0_0j8 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t8
private theorem n7235_0_0j9 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7235_0_0v (by simp) n7235_0_0t9
private theorem n7235_0_0j4 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7235_valid endpointValue7236_valid endpointPass7235_4
private theorem n7235_0_0j10 : SpanFeatureComponent (atomOwner ⟨7235,by decide⟩) 131 (⟨58295861,88473600,by decide,by decide⟩ : ℚ) (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7235_valid endpointValue7236_valid endpointPass7235_10
theorem atomReplay7235 : Numerics.SpanFeatureBounds (atomOwner ⟨7235,by decide⟩) (atomSpan ⟨7235,by decide⟩) (atomLeft ⟨7235,by decide⟩) (atomRight ⟨7235,by decide⟩) := by
  have hs : atomSpan ⟨7235,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7235,by decide⟩ = (⟨58295861,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7235,by decide⟩ = (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7235_0_0j0
  · exact n7235_0_0j1
  · exact n7235_0_0j2
  · exact n7235_0_0j3
  · exact n7235_0_0j4
  · exact n7235_0_0j5
  · exact n7235_0_0j6
  · exact n7235_0_0j7
  · exact n7235_0_0j8
  · exact n7235_0_0j9
  · exact n7235_0_0j10
private theorem n7236_0_0j0 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t0
private theorem n7236_0_0j1 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t1
private theorem n7236_0_0j2 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t2
private theorem n7236_0_0j3 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t3
private theorem n7236_0_0j5 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t5
private theorem n7236_0_0j6 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7236_0_0v (fun _ => activeSpan131) n7236_0_0t6
private theorem n7236_0_0j7 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t7
private theorem n7236_0_0j8 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t8
private theorem n7236_0_0j9 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7236_0_0v (by simp) n7236_0_0t9
private theorem n7236_0_0j4 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7236_valid endpointValue7237_valid endpointPass7236_4
private theorem n7236_0_0j10 : SpanFeatureComponent (atomOwner ⟨7236,by decide⟩) 131 (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7236_valid endpointValue7237_valid endpointPass7236_10
theorem atomReplay7236 : Numerics.SpanFeatureBounds (atomOwner ⟨7236,by decide⟩) (atomSpan ⟨7236,by decide⟩) (atomLeft ⟨7236,by decide⟩) (atomRight ⟨7236,by decide⟩) := by
  have hs : atomSpan ⟨7236,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7236,by decide⟩ = (⟨1105476053,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7236,by decide⟩ = (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7236_0_0j0
  · exact n7236_0_0j1
  · exact n7236_0_0j2
  · exact n7236_0_0j3
  · exact n7236_0_0j4
  · exact n7236_0_0j5
  · exact n7236_0_0j6
  · exact n7236_0_0j7
  · exact n7236_0_0j8
  · exact n7236_0_0j9
  · exact n7236_0_0j10
private theorem n7237_0_0j0 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t0
private theorem n7237_0_0j1 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t1
private theorem n7237_0_0j2 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t2
private theorem n7237_0_0j3 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t3
private theorem n7237_0_0j5 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t5
private theorem n7237_0_0j6 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7237_0_0v (fun _ => activeSpan131) n7237_0_0t6
private theorem n7237_0_0j7 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t7
private theorem n7237_0_0j8 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t8
private theorem n7237_0_0j9 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7237_0_0v (by simp) n7237_0_0t9
private theorem n7237_0_0j4 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7237_valid endpointValue7238_valid endpointPass7237_4
private theorem n7237_0_0j10 : SpanFeatureComponent (atomOwner ⟨7237,by decide⟩) 131 (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7237_valid endpointValue7238_valid endpointPass7237_10
theorem atomReplay7237 : Numerics.SpanFeatureBounds (atomOwner ⟨7237,by decide⟩) (atomSpan ⟨7237,by decide⟩) (atomLeft ⟨7237,by decide⟩) (atomRight ⟨7237,by decide⟩) := by
  have hs : atomSpan ⟨7237,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7237,by decide⟩ = (⟨3731028139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7237,by decide⟩ = (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7237_0_0j0
  · exact n7237_0_0j1
  · exact n7237_0_0j2
  · exact n7237_0_0j3
  · exact n7237_0_0j4
  · exact n7237_0_0j5
  · exact n7237_0_0j6
  · exact n7237_0_0j7
  · exact n7237_0_0j8
  · exact n7237_0_0j9
  · exact n7237_0_0j10
private theorem n7238_0_0j0 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t0
private theorem n7238_0_0j1 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t1
private theorem n7238_0_0j2 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t2
private theorem n7238_0_0j3 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t3
private theorem n7238_0_0j5 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t5
private theorem n7238_0_0j6 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7238_0_0v (fun _ => activeSpan131) n7238_0_0t6
private theorem n7238_0_0j7 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t7
private theorem n7238_0_0j8 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t8
private theorem n7238_0_0j9 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7238_0_0v (by simp) n7238_0_0t9
private theorem n7238_0_0j4 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7238_valid endpointValue7239_valid endpointPass7238_4
private theorem n7238_0_0j10 : SpanFeatureComponent (atomOwner ⟨7238,by decide⟩) 131 (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) (⟨17273707,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7238_valid endpointValue7239_valid endpointPass7238_10
theorem atomReplay7238 : Numerics.SpanFeatureBounds (atomOwner ⟨7238,by decide⟩) (atomSpan ⟨7238,by decide⟩) (atomLeft ⟨7238,by decide⟩) (atomRight ⟨7238,by decide⟩) := by
  have hs : atomSpan ⟨7238,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7238,by decide⟩ = (⟨29848595869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7238,by decide⟩ = (⟨17273707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7238_0_0j0
  · exact n7238_0_0j1
  · exact n7238_0_0j2
  · exact n7238_0_0j3
  · exact n7238_0_0j4
  · exact n7238_0_0j5
  · exact n7238_0_0j6
  · exact n7238_0_0j7
  · exact n7238_0_0j8
  · exact n7238_0_0j9
  · exact n7238_0_0j10
private theorem n7239_0_0j0 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t0
private theorem n7239_0_0j1 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t1
private theorem n7239_0_0j2 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t2
private theorem n7239_0_0j3 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t3
private theorem n7239_0_0j5 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t5
private theorem n7239_0_0j6 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7239_0_0v (fun _ => activeSpan131) n7239_0_0t6
private theorem n7239_0_0j7 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t7
private theorem n7239_0_0j8 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t8
private theorem n7239_0_0j9 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7239_0_0v (by simp) n7239_0_0t9
private theorem n7239_0_0j4 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7239_valid endpointValue7240_valid endpointPass7239_4
private theorem n7239_0_0j10 : SpanFeatureComponent (atomOwner ⟨7239,by decide⟩) 131 (⟨17273707,26214400,by decide,by decide⟩ : ℚ) (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7239_valid endpointValue7240_valid endpointPass7239_10
theorem atomReplay7239 : Numerics.SpanFeatureBounds (atomOwner ⟨7239,by decide⟩) (atomSpan ⟨7239,by decide⟩) (atomLeft ⟨7239,by decide⟩) (atomRight ⟨7239,by decide⟩) := by
  have hs : atomSpan ⟨7239,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7239,by decide⟩ = (⟨17273707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7239,by decide⟩ = (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7239_0_0j0
  · exact n7239_0_0j1
  · exact n7239_0_0j2
  · exact n7239_0_0j3
  · exact n7239_0_0j4
  · exact n7239_0_0j5
  · exact n7239_0_0j6
  · exact n7239_0_0j7
  · exact n7239_0_0j8
  · exact n7239_0_0j9
  · exact n7239_0_0j10
private theorem n7240_0_0j0 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t0
private theorem n7240_0_0j1 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t1
private theorem n7240_0_0j2 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t2
private theorem n7240_0_0j3 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t3
private theorem n7240_0_0j5 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t5
private theorem n7240_0_0j6 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7240_0_0v (fun _ => activeSpan131) n7240_0_0t6
private theorem n7240_0_0j7 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t7
private theorem n7240_0_0j8 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t8
private theorem n7240_0_0j9 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7240_0_0v (by simp) n7240_0_0t9
private theorem n7240_0_0j4 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7240_valid endpointValue7241_valid endpointPass7240_4
private theorem n7240_0_0j10 : SpanFeatureComponent (atomOwner ⟨7240,by decide⟩) 131 (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7240_valid endpointValue7241_valid endpointPass7240_10
theorem atomReplay7240 : Numerics.SpanFeatureBounds (atomOwner ⟨7240,by decide⟩) (atomSpan ⟨7240,by decide⟩) (atomLeft ⟨7240,by decide⟩) (atomRight ⟨7240,by decide⟩) := by
  have hs : atomSpan ⟨7240,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7240,by decide⟩ = (⟨29849334587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7240,by decide⟩ = (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7240_0_0j0
  · exact n7240_0_0j1
  · exact n7240_0_0j2
  · exact n7240_0_0j3
  · exact n7240_0_0j4
  · exact n7240_0_0j5
  · exact n7240_0_0j6
  · exact n7240_0_0j7
  · exact n7240_0_0j8
  · exact n7240_0_0j9
  · exact n7240_0_0j10
private theorem n7241_0_0j0 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t0
private theorem n7241_0_0j1 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t1
private theorem n7241_0_0j2 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t2
private theorem n7241_0_0j3 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t3
private theorem n7241_0_0j5 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t5
private theorem n7241_0_0j6 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7241_0_0v (fun _ => activeSpan131) n7241_0_0t6
private theorem n7241_0_0j7 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t7
private theorem n7241_0_0j8 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t8
private theorem n7241_0_0j9 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7241_0_0v (by simp) n7241_0_0t9
private theorem n7241_0_0j4 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7241_valid endpointValue7242_valid endpointPass7241_4
private theorem n7241_0_0j10 : SpanFeatureComponent (atomOwner ⟨7241,by decide⟩) 131 (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7241_valid endpointValue7242_valid endpointPass7241_10
theorem atomReplay7241 : Numerics.SpanFeatureBounds (atomOwner ⟨7241,by decide⟩) (atomSpan ⟨7241,by decide⟩) (atomLeft ⟨7241,by decide⟩) (atomRight ⟨7241,by decide⟩) := by
  have hs : atomSpan ⟨7241,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7241,by decide⟩ = (⟨3731212817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7241,by decide⟩ = (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7241_0_0j0
  · exact n7241_0_0j1
  · exact n7241_0_0j2
  · exact n7241_0_0j3
  · exact n7241_0_0j4
  · exact n7241_0_0j5
  · exact n7241_0_0j6
  · exact n7241_0_0j7
  · exact n7241_0_0j8
  · exact n7241_0_0j9
  · exact n7241_0_0j10
private theorem n7242_0_0j0 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t0
private theorem n7242_0_0j1 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t1
private theorem n7242_0_0j2 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t2
private theorem n7242_0_0j3 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t3
private theorem n7242_0_0j5 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t5
private theorem n7242_0_0j6 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7242_0_0v (fun _ => activeSpan131) n7242_0_0t6
private theorem n7242_0_0j7 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t7
private theorem n7242_0_0j8 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t8
private theorem n7242_0_0j9 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7242_0_0v (by simp) n7242_0_0t9
private theorem n7242_0_0j4 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7242_valid endpointValue7243_valid endpointPass7242_4
private theorem n7242_0_0j10 : SpanFeatureComponent (atomOwner ⟨7242,by decide⟩) 131 (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) (⟨910963,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7242_valid endpointValue7243_valid endpointPass7242_10
theorem atomReplay7242 : Numerics.SpanFeatureBounds (atomOwner ⟨7242,by decide⟩) (atomSpan ⟨7242,by decide⟩) (atomLeft ⟨7242,by decide⟩) (atomRight ⟨7242,by decide⟩) := by
  have hs : atomSpan ⟨7242,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7242,by decide⟩ = (⟨1105558131,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7242,by decide⟩ = (⟨910963,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7242_0_0j0
  · exact n7242_0_0j1
  · exact n7242_0_0j2
  · exact n7242_0_0j3
  · exact n7242_0_0j4
  · exact n7242_0_0j5
  · exact n7242_0_0j6
  · exact n7242_0_0j7
  · exact n7242_0_0j8
  · exact n7242_0_0j9
  · exact n7242_0_0j10
private theorem n7243_0_0j0 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t0
private theorem n7243_0_0j1 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t1
private theorem n7243_0_0j2 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t2
private theorem n7243_0_0j3 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t3
private theorem n7243_0_0j5 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t5
private theorem n7243_0_0j6 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7243_0_0v (fun _ => activeSpan131) n7243_0_0t6
private theorem n7243_0_0j7 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t7
private theorem n7243_0_0j8 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t8
private theorem n7243_0_0j9 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7243_0_0v (by simp) n7243_0_0t9
private theorem n7243_0_0j4 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7243_valid endpointValue7244_valid endpointPass7243_4
private theorem n7243_0_0j10 : SpanFeatureComponent (atomOwner ⟨7243,by decide⟩) 131 (⟨910963,1382400,by decide,by decide⟩ : ℚ) (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7243_valid endpointValue7244_valid endpointPass7243_10
theorem atomReplay7243 : Numerics.SpanFeatureBounds (atomOwner ⟨7243,by decide⟩) (atomSpan ⟨7243,by decide⟩) (atomLeft ⟨7243,by decide⟩) (atomRight ⟨7243,by decide⟩) := by
  have hs : atomSpan ⟨7243,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7243,by decide⟩ = (⟨910963,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7243,by decide⟩ = (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7243_0_0j0
  · exact n7243_0_0j1
  · exact n7243_0_0j2
  · exact n7243_0_0j3
  · exact n7243_0_0j4
  · exact n7243_0_0j5
  · exact n7243_0_0j6
  · exact n7243_0_0j7
  · exact n7243_0_0j8
  · exact n7243_0_0j9
  · exact n7243_0_0j10
private theorem n7244_0_0j0 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t0
private theorem n7244_0_0j1 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t1
private theorem n7244_0_0j2 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t2
private theorem n7244_0_0j3 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t3
private theorem n7244_0_0j5 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t5
private theorem n7244_0_0j6 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7244_0_0v (fun _ => activeSpan131) n7244_0_0t6
private theorem n7244_0_0j7 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t7
private theorem n7244_0_0j8 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t8
private theorem n7244_0_0j9 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7244_0_0v (by simp) n7244_0_0t9
private theorem n7244_0_0j4 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7244_valid endpointValue7245_valid endpointPass7244_4
private theorem n7244_0_0j10 : SpanFeatureComponent (atomOwner ⟨7244,by decide⟩) 131 (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) (⟨138199837,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7244_valid endpointValue7245_valid endpointPass7244_10
theorem atomReplay7244 : Numerics.SpanFeatureBounds (atomOwner ⟨7244,by decide⟩) (atomSpan ⟨7244,by decide⟩) (atomLeft ⟨7244,by decide⟩) (atomRight ⟨7244,by decide⟩) := by
  have hs : atomSpan ⟨7244,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7244,by decide⟩ = (⟨29850800671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7244,by decide⟩ = (⟨138199837,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7244_0_0j0
  · exact n7244_0_0j1
  · exact n7244_0_0j2
  · exact n7244_0_0j3
  · exact n7244_0_0j4
  · exact n7244_0_0j5
  · exact n7244_0_0j6
  · exact n7244_0_0j7
  · exact n7244_0_0j8
  · exact n7244_0_0j9
  · exact n7244_0_0j10
private theorem n7245_0_0j0 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t0
private theorem n7245_0_0j1 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t1
private theorem n7245_0_0j2 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t2
private theorem n7245_0_0j3 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t3
private theorem n7245_0_0j5 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t5
private theorem n7245_0_0j6 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7245_0_0v (fun _ => activeSpan131) n7245_0_0t6
private theorem n7245_0_0j7 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t7
private theorem n7245_0_0j8 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t8
private theorem n7245_0_0j9 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7245_0_0v (by simp) n7245_0_0t9
private theorem n7245_0_0j4 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7245_valid endpointValue7246_valid endpointPass7245_4
private theorem n7245_0_0j10 : SpanFeatureComponent (atomOwner ⟨7245,by decide⟩) 131 (⟨138199837,209715200,by decide,by decide⟩ : ℚ) (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7245_valid endpointValue7246_valid endpointPass7245_10
theorem atomReplay7245 : Numerics.SpanFeatureBounds (atomOwner ⟨7245,by decide⟩) (atomSpan ⟨7245,by decide⟩) (atomLeft ⟨7245,by decide⟩) (atomRight ⟨7245,by decide⟩) := by
  have hs : atomSpan ⟨7245,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7245,by decide⟩ = (⟨138199837,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7245,by decide⟩ = (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7245_0_0j0
  · exact n7245_0_0j1
  · exact n7245_0_0j2
  · exact n7245_0_0j3
  · exact n7245_0_0j4
  · exact n7245_0_0j5
  · exact n7245_0_0j6
  · exact n7245_0_0j7
  · exact n7245_0_0j8
  · exact n7245_0_0j9
  · exact n7245_0_0j10
private theorem n7246_0_0j0 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t0
private theorem n7246_0_0j1 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t1
private theorem n7246_0_0j2 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t2
private theorem n7246_0_0j3 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t3
private theorem n7246_0_0j5 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t5
private theorem n7246_0_0j6 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7246_0_0v (fun _ => activeSpan131) n7246_0_0t6
private theorem n7246_0_0j7 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t7
private theorem n7246_0_0j8 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t8
private theorem n7246_0_0j9 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7246_0_0v (by simp) n7246_0_0t9
private theorem n7246_0_0j4 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7246_valid endpointValue7247_valid endpointPass7246_4
private theorem n7246_0_0j10 : SpanFeatureComponent (atomOwner ⟨7246,by decide⟩) 131 (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) (⟨466435783,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7246_valid endpointValue7247_valid endpointPass7246_10
theorem atomReplay7246 : Numerics.SpanFeatureBounds (atomOwner ⟨7246,by decide⟩) (atomSpan ⟨7246,by decide⟩) (atomLeft ⟨7246,by decide⟩) (atomRight ⟨7246,by decide⟩) := by
  have hs : atomSpan ⟨7246,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7246,by decide⟩ = (⟨29851527941,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7246,by decide⟩ = (⟨466435783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7246_0_0j0
  · exact n7246_0_0j1
  · exact n7246_0_0j2
  · exact n7246_0_0j3
  · exact n7246_0_0j4
  · exact n7246_0_0j5
  · exact n7246_0_0j6
  · exact n7246_0_0j7
  · exact n7246_0_0j8
  · exact n7246_0_0j9
  · exact n7246_0_0j10
private theorem n7247_0_0j0 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t0
private theorem n7247_0_0j1 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t1
private theorem n7247_0_0j2 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t2
private theorem n7247_0_0j3 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t3
private theorem n7247_0_0j5 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t5
private theorem n7247_0_0j6 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7247_0_0v (fun _ => activeSpan131) n7247_0_0t6
private theorem n7247_0_0j7 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t7
private theorem n7247_0_0j8 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t8
private theorem n7247_0_0j9 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7247_0_0v (by simp) n7247_0_0t9
private theorem n7247_0_0j4 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7247_valid endpointValue7248_valid endpointPass7247_4
private theorem n7247_0_0j10 : SpanFeatureComponent (atomOwner ⟨7247,by decide⟩) 131 (⟨466435783,707788800,by decide,by decide⟩ : ℚ) (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7247_valid endpointValue7248_valid endpointPass7247_10
theorem atomReplay7247 : Numerics.SpanFeatureBounds (atomOwner ⟨7247,by decide⟩) (atomSpan ⟨7247,by decide⟩) (atomLeft ⟨7247,by decide⟩) (atomRight ⟨7247,by decide⟩) := by
  have hs : atomSpan ⟨7247,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7247,by decide⟩ = (⟨466435783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7247,by decide⟩ = (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7247_0_0j0
  · exact n7247_0_0j1
  · exact n7247_0_0j2
  · exact n7247_0_0j3
  · exact n7247_0_0j4
  · exact n7247_0_0j5
  · exact n7247_0_0j6
  · exact n7247_0_0j7
  · exact n7247_0_0j8
  · exact n7247_0_0j9
  · exact n7247_0_0j10
private theorem n7248_0_0j0 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t0
private theorem n7248_0_0j1 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t1
private theorem n7248_0_0j2 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t2
private theorem n7248_0_0j3 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t3
private theorem n7248_0_0j5 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t5
private theorem n7248_0_0j6 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7248_0_0v (fun _ => activeSpan131) n7248_0_0t6
private theorem n7248_0_0j7 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t7
private theorem n7248_0_0j8 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t8
private theorem n7248_0_0j9 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7248_0_0v (by simp) n7248_0_0t9
private theorem n7248_0_0j4 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7248_valid endpointValue7249_valid endpointPass7248_4
private theorem n7248_0_0j10 : SpanFeatureComponent (atomOwner ⟨7248,by decide⟩) 131 (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7248_valid endpointValue7249_valid endpointPass7248_10
theorem atomReplay7248 : Numerics.SpanFeatureBounds (atomOwner ⟨7248,by decide⟩) (atomSpan ⟨7248,by decide⟩) (atomLeft ⟨7248,by decide⟩) (atomRight ⟨7248,by decide⟩) := by
  have hs : atomSpan ⟨7248,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7248,by decide⟩ = (⟨1105638937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7248,by decide⟩ = (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7248_0_0j0
  · exact n7248_0_0j1
  · exact n7248_0_0j2
  · exact n7248_0_0j3
  · exact n7248_0_0j4
  · exact n7248_0_0j5
  · exact n7248_0_0j6
  · exact n7248_0_0j7
  · exact n7248_0_0j8
  · exact n7248_0_0j9
  · exact n7248_0_0j10
private theorem n7249_0_0j0 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t0
private theorem n7249_0_0j1 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t1
private theorem n7249_0_0j2 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t2
private theorem n7249_0_0j3 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t3
private theorem n7249_0_0j5 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t5
private theorem n7249_0_0j6 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7249_0_0v (fun _ => activeSpan131) n7249_0_0t6
private theorem n7249_0_0j7 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t7
private theorem n7249_0_0j8 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t8
private theorem n7249_0_0j9 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7249_0_0v (by simp) n7249_0_0t9
private theorem n7249_0_0j4 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7249_valid endpointValue7250_valid endpointPass7249_4
private theorem n7249_0_0j10 : SpanFeatureComponent (atomOwner ⟨7249,by decide⟩) 131 (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7249_valid endpointValue7250_valid endpointPass7249_10
theorem atomReplay7249 : Numerics.SpanFeatureBounds (atomOwner ⟨7249,by decide⟩) (atomSpan ⟨7249,by decide⟩) (atomLeft ⟨7249,by decide⟩) (atomRight ⟨7249,by decide⟩) := by
  have hs : atomSpan ⟨7249,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7249,by decide⟩ = (⟨3731576437,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7249,by decide⟩ = (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7249_0_0j0
  · exact n7249_0_0j1
  · exact n7249_0_0j2
  · exact n7249_0_0j3
  · exact n7249_0_0j4
  · exact n7249_0_0j5
  · exact n7249_0_0j6
  · exact n7249_0_0j7
  · exact n7249_0_0j8
  · exact n7249_0_0j9
  · exact n7249_0_0j10
private theorem n7250_0_0j0 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t0
private theorem n7250_0_0j1 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t1
private theorem n7250_0_0j2 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t2
private theorem n7250_0_0j3 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t3
private theorem n7250_0_0j5 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t5
private theorem n7250_0_0j6 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7250_0_0v (fun _ => activeSpan131) n7250_0_0t6
private theorem n7250_0_0j7 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t7
private theorem n7250_0_0j8 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t8
private theorem n7250_0_0j9 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7250_0_0v (by simp) n7250_0_0t9
private theorem n7250_0_0j4 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7250_valid endpointValue7251_valid endpointPass7250_4
private theorem n7250_0_0j10 : SpanFeatureComponent (atomOwner ⟨7250,by decide⟩) 131 (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) (⟨2159529,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7250_valid endpointValue7251_valid endpointPass7250_10
theorem atomReplay7250 : Numerics.SpanFeatureBounds (atomOwner ⟨7250,by decide⟩) (atomSpan ⟨7250,by decide⟩) (atomLeft ⟨7250,by decide⟩) (atomRight ⟨7250,by decide⟩) := by
  have hs : atomSpan ⟨7250,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7250,by decide⟩ = (⟨29852970697,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7250,by decide⟩ = (⟨2159529,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7250_0_0j0
  · exact n7250_0_0j1
  · exact n7250_0_0j2
  · exact n7250_0_0j3
  · exact n7250_0_0j4
  · exact n7250_0_0j5
  · exact n7250_0_0j6
  · exact n7250_0_0j7
  · exact n7250_0_0j8
  · exact n7250_0_0j9
  · exact n7250_0_0j10
private theorem n7251_0_0j0 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t0
private theorem n7251_0_0j1 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t1
private theorem n7251_0_0j2 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t2
private theorem n7251_0_0j3 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t3
private theorem n7251_0_0j5 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t5
private theorem n7251_0_0j6 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7251_0_0v (fun _ => activeSpan131) n7251_0_0t6
private theorem n7251_0_0j7 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t7
private theorem n7251_0_0j8 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t8
private theorem n7251_0_0j9 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7251_0_0v (by simp) n7251_0_0t9
private theorem n7251_0_0j4 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7251_valid endpointValue7252_valid endpointPass7251_4
private theorem n7251_0_0j10 : SpanFeatureComponent (atomOwner ⟨7251,by decide⟩) 131 (⟨2159529,3276800,by decide,by decide⟩ : ℚ) (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7251_valid endpointValue7252_valid endpointPass7251_10
theorem atomReplay7251 : Numerics.SpanFeatureBounds (atomOwner ⟨7251,by decide⟩) (atomSpan ⟨7251,by decide⟩) (atomLeft ⟨7251,by decide⟩) (atomRight ⟨7251,by decide⟩) := by
  have hs : atomSpan ⟨7251,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7251,by decide⟩ = (⟨2159529,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7251,by decide⟩ = (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7251_0_0j0
  · exact n7251_0_0j1
  · exact n7251_0_0j2
  · exact n7251_0_0j3
  · exact n7251_0_0j4
  · exact n7251_0_0j5
  · exact n7251_0_0j6
  · exact n7251_0_0j7
  · exact n7251_0_0j8
  · exact n7251_0_0j9
  · exact n7251_0_0j10
private theorem n7252_0_0j0 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t0
private theorem n7252_0_0j1 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t1
private theorem n7252_0_0j2 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t2
private theorem n7252_0_0j3 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t3
private theorem n7252_0_0j5 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t5
private theorem n7252_0_0j6 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7252_0_0v (fun _ => activeSpan131) n7252_0_0t6
private theorem n7252_0_0j7 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t7
private theorem n7252_0_0j8 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t8
private theorem n7252_0_0j9 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7252_0_0v (by simp) n7252_0_0t9
private theorem n7252_0_0j4 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7252_valid endpointValue7253_valid endpointPass7252_4
private theorem n7252_0_0j10 : SpanFeatureComponent (atomOwner ⟨7252,by decide⟩) 131 (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7252_valid endpointValue7253_valid endpointPass7252_10
theorem atomReplay7252 : Numerics.SpanFeatureBounds (atomOwner ⟨7252,by decide⟩) (atomSpan ⟨7252,by decide⟩) (atomLeft ⟨7252,by decide⟩) (atomRight ⟨7252,by decide⟩) := by
  have hs : atomSpan ⟨7252,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7252,by decide⟩ = (⟨29853686087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7252,by decide⟩ = (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7252_0_0j0
  · exact n7252_0_0j1
  · exact n7252_0_0j2
  · exact n7252_0_0j3
  · exact n7252_0_0j4
  · exact n7252_0_0j5
  · exact n7252_0_0j6
  · exact n7252_0_0j7
  · exact n7252_0_0j8
  · exact n7252_0_0j9
  · exact n7252_0_0j10
private theorem n7253_0_0j0 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t0
private theorem n7253_0_0j1 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t1
private theorem n7253_0_0j2 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t2
private theorem n7253_0_0j3 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t3
private theorem n7253_0_0j5 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t5
private theorem n7253_0_0j6 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7253_0_0v (fun _ => activeSpan131) n7253_0_0t6
private theorem n7253_0_0j7 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t7
private theorem n7253_0_0j8 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t8
private theorem n7253_0_0j9 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7253_0_0v (by simp) n7253_0_0t9
private theorem n7253_0_0j4 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7253_valid endpointValue7254_valid endpointPass7253_4
private theorem n7253_0_0j10 : SpanFeatureComponent (atomOwner ⟨7253,by decide⟩) 131 (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7253_valid endpointValue7254_valid endpointPass7253_10
theorem atomReplay7253 : Numerics.SpanFeatureBounds (atomOwner ⟨7253,by decide⟩) (atomSpan ⟨7253,by decide⟩) (atomLeft ⟨7253,by decide⟩) (atomRight ⟨7253,by decide⟩) := by
  have hs : atomSpan ⟨7253,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7253,by decide⟩ = (⟨3731755283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7253,by decide⟩ = (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7253_0_0j0
  · exact n7253_0_0j1
  · exact n7253_0_0j2
  · exact n7253_0_0j3
  · exact n7253_0_0j4
  · exact n7253_0_0j5
  · exact n7253_0_0j6
  · exact n7253_0_0j7
  · exact n7253_0_0j8
  · exact n7253_0_0j9
  · exact n7253_0_0j10
private theorem n7254_0_0j0 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t0
private theorem n7254_0_0j1 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t1
private theorem n7254_0_0j2 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t2
private theorem n7254_0_0j3 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t3
private theorem n7254_0_0j5 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t5
private theorem n7254_0_0j6 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7254_0_0v (fun _ => activeSpan131) n7254_0_0t6
private theorem n7254_0_0j7 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t7
private theorem n7254_0_0j8 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t8
private theorem n7254_0_0j9 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7254_0_0v (by simp) n7254_0_0t9
private theorem n7254_0_0j4 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7254_valid endpointValue7255_valid endpointPass7254_4
private theorem n7254_0_0j10 : SpanFeatureComponent (atomOwner ⟨7254,by decide⟩) 131 (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) (⟨466480493,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7254_valid endpointValue7255_valid endpointPass7254_10
theorem atomReplay7254 : Numerics.SpanFeatureBounds (atomOwner ⟨7254,by decide⟩) (atomSpan ⟨7254,by decide⟩) (atomLeft ⟨7254,by decide⟩) (atomRight ⟨7254,by decide⟩) := by
  have hs : atomSpan ⟨7254,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7254,by decide⟩ = (⟨1105718423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7254,by decide⟩ = (⟨466480493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7254_0_0j0
  · exact n7254_0_0j1
  · exact n7254_0_0j2
  · exact n7254_0_0j3
  · exact n7254_0_0j4
  · exact n7254_0_0j5
  · exact n7254_0_0j6
  · exact n7254_0_0j7
  · exact n7254_0_0j8
  · exact n7254_0_0j9
  · exact n7254_0_0j10
private theorem n7255_0_0j0 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t0
private theorem n7255_0_0j1 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t1
private theorem n7255_0_0j2 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t2
private theorem n7255_0_0j3 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t3
private theorem n7255_0_0j5 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t5
private theorem n7255_0_0j6 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7255_0_0v (fun _ => activeSpan131) n7255_0_0t6
private theorem n7255_0_0j7 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t7
private theorem n7255_0_0j8 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t8
private theorem n7255_0_0j9 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7255_0_0v (by simp) n7255_0_0t9
private theorem n7255_0_0j4 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7255_valid endpointValue7256_valid endpointPass7255_4
private theorem n7255_0_0j10 : SpanFeatureComponent (atomOwner ⟨7255,by decide⟩) 131 (⟨466480493,707788800,by decide,by decide⟩ : ℚ) (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7255_valid endpointValue7256_valid endpointPass7255_10
theorem atomReplay7255 : Numerics.SpanFeatureBounds (atomOwner ⟨7255,by decide⟩) (atomSpan ⟨7255,by decide⟩) (atomLeft ⟨7255,by decide⟩) (atomRight ⟨7255,by decide⟩) := by
  have hs : atomSpan ⟨7255,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7255,by decide⟩ = (⟨466480493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7255,by decide⟩ = (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7255_0_0j0
  · exact n7255_0_0j1
  · exact n7255_0_0j2
  · exact n7255_0_0j3
  · exact n7255_0_0j4
  · exact n7255_0_0j5
  · exact n7255_0_0j6
  · exact n7255_0_0j7
  · exact n7255_0_0j8
  · exact n7255_0_0j9
  · exact n7255_0_0j10
private theorem n7256_0_0j0 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t0
private theorem n7256_0_0j1 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t1
private theorem n7256_0_0j2 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t2
private theorem n7256_0_0j3 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t3
private theorem n7256_0_0j5 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t5
private theorem n7256_0_0j6 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7256_0_0v (fun _ => activeSpan131) n7256_0_0t6
private theorem n7256_0_0j7 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t7
private theorem n7256_0_0j8 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t8
private theorem n7256_0_0j9 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7256_0_0v (by simp) n7256_0_0t9
private theorem n7256_0_0j4 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7256_valid endpointValue7257_valid endpointPass7256_4
private theorem n7256_0_0j10 : SpanFeatureComponent (atomOwner ⟨7256,by decide⟩) 131 (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) (⟨138219707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7256_valid endpointValue7257_valid endpointPass7256_10
theorem atomReplay7256 : Numerics.SpanFeatureBounds (atomOwner ⟨7256,by decide⟩) (atomSpan ⟨7256,by decide⟩) (atomLeft ⟨7256,by decide⟩) (atomRight ⟨7256,by decide⟩) := by
  have hs : atomSpan ⟨7256,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7256,by decide⟩ = (⟨29855104651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7256,by decide⟩ = (⟨138219707,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7256_0_0j0
  · exact n7256_0_0j1
  · exact n7256_0_0j2
  · exact n7256_0_0j3
  · exact n7256_0_0j4
  · exact n7256_0_0j5
  · exact n7256_0_0j6
  · exact n7256_0_0j7
  · exact n7256_0_0j8
  · exact n7256_0_0j9
  · exact n7256_0_0j10
private theorem n7257_0_0j0 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t0
private theorem n7257_0_0j1 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t1
private theorem n7257_0_0j2 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t2
private theorem n7257_0_0j3 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t3
private theorem n7257_0_0j5 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t5
private theorem n7257_0_0j6 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7257_0_0v (fun _ => activeSpan131) n7257_0_0t6
private theorem n7257_0_0j7 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t7
private theorem n7257_0_0j8 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t8
private theorem n7257_0_0j9 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7257_0_0v (by simp) n7257_0_0t9
private theorem n7257_0_0j4 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7257_valid endpointValue7258_valid endpointPass7257_4
private theorem n7257_0_0j10 : SpanFeatureComponent (atomOwner ⟨7257,by decide⟩) 131 (⟨138219707,209715200,by decide,by decide⟩ : ℚ) (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7257_valid endpointValue7258_valid endpointPass7257_10
theorem atomReplay7257 : Numerics.SpanFeatureBounds (atomOwner ⟨7257,by decide⟩) (atomSpan ⟨7257,by decide⟩) (atomLeft ⟨7257,by decide⟩) (atomRight ⟨7257,by decide⟩) := by
  have hs : atomSpan ⟨7257,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7257,by decide⟩ = (⟨138219707,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7257,by decide⟩ = (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7257_0_0j0
  · exact n7257_0_0j1
  · exact n7257_0_0j2
  · exact n7257_0_0j3
  · exact n7257_0_0j4
  · exact n7257_0_0j5
  · exact n7257_0_0j6
  · exact n7257_0_0j7
  · exact n7257_0_0j8
  · exact n7257_0_0j9
  · exact n7257_0_0j10
private theorem n7258_0_0j0 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t0
private theorem n7258_0_0j1 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t1
private theorem n7258_0_0j2 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t2
private theorem n7258_0_0j3 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t3
private theorem n7258_0_0j5 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t5
private theorem n7258_0_0j6 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7258_0_0v (fun _ => activeSpan131) n7258_0_0t6
private theorem n7258_0_0j7 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t7
private theorem n7258_0_0j8 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t8
private theorem n7258_0_0j9 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7258_0_0v (by simp) n7258_0_0t9
private theorem n7258_0_0j4 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7258_valid endpointValue7259_valid endpointPass7258_4
private theorem n7258_0_0j10 : SpanFeatureComponent (atomOwner ⟨7258,by decide⟩) 131 (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) (⟨7289101,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7258_valid endpointValue7259_valid endpointPass7258_10
theorem atomReplay7258 : Numerics.SpanFeatureBounds (atomOwner ⟨7258,by decide⟩) (atomSpan ⟨7258,by decide⟩) (atomLeft ⟨7258,by decide⟩) (atomRight ⟨7258,by decide⟩) := by
  have hs : atomSpan ⟨7258,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7258,by decide⟩ = (⟨29855807729,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7258,by decide⟩ = (⟨7289101,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7258_0_0j0
  · exact n7258_0_0j1
  · exact n7258_0_0j2
  · exact n7258_0_0j3
  · exact n7258_0_0j4
  · exact n7258_0_0j5
  · exact n7258_0_0j6
  · exact n7258_0_0j7
  · exact n7258_0_0j8
  · exact n7258_0_0j9
  · exact n7258_0_0j10
private theorem n7259_0_0j0 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t0
private theorem n7259_0_0j1 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t1
private theorem n7259_0_0j2 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t2
private theorem n7259_0_0j3 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t3
private theorem n7259_0_0j5 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t5
private theorem n7259_0_0j6 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7259_0_0v (fun _ => activeSpan131) n7259_0_0t6
private theorem n7259_0_0j7 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t7
private theorem n7259_0_0j8 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t8
private theorem n7259_0_0j9 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7259_0_0v (by simp) n7259_0_0t9
private theorem n7259_0_0j4 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7259_valid endpointValue7260_valid endpointPass7259_4
private theorem n7259_0_0j10 : SpanFeatureComponent (atomOwner ⟨7259,by decide⟩) 131 (⟨7289101,11059200,by decide,by decide⟩ : ℚ) (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7259_valid endpointValue7260_valid endpointPass7259_10
theorem atomReplay7259 : Numerics.SpanFeatureBounds (atomOwner ⟨7259,by decide⟩) (atomSpan ⟨7259,by decide⟩) (atomLeft ⟨7259,by decide⟩) (atomRight ⟨7259,by decide⟩) := by
  have hs : atomSpan ⟨7259,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7259,by decide⟩ = (⟨7289101,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7259,by decide⟩ = (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7259_0_0j0
  · exact n7259_0_0j1
  · exact n7259_0_0j2
  · exact n7259_0_0j3
  · exact n7259_0_0j4
  · exact n7259_0_0j5
  · exact n7259_0_0j6
  · exact n7259_0_0j7
  · exact n7259_0_0j8
  · exact n7259_0_0j9
  · exact n7259_0_0j10
private theorem n7260_0_0j0 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t0
private theorem n7260_0_0j1 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t1
private theorem n7260_0_0j2 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t2
private theorem n7260_0_0j3 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t3
private theorem n7260_0_0j5 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t5
private theorem n7260_0_0j6 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7260_0_0v (fun _ => activeSpan131) n7260_0_0t6
private theorem n7260_0_0j7 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t7
private theorem n7260_0_0j8 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t8
private theorem n7260_0_0j9 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7260_0_0v (by simp) n7260_0_0t9
private theorem n7260_0_0j4 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7260_valid endpointValue7261_valid endpointPass7260_4
private theorem n7260_0_0j10 : SpanFeatureComponent (atomOwner ⟨7260,by decide⟩) 131 (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7260_valid endpointValue7261_valid endpointPass7260_10
theorem atomReplay7260 : Numerics.SpanFeatureBounds (atomOwner ⟨7260,by decide⟩) (atomSpan ⟨7260,by decide⟩) (atomLeft ⟨7260,by decide⟩) (atomRight ⟨7260,by decide⟩) := by
  have hs : atomSpan ⟨7260,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7260,by decide⟩ = (⟨1105796541,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7260,by decide⟩ = (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7260_0_0j0
  · exact n7260_0_0j1
  · exact n7260_0_0j2
  · exact n7260_0_0j3
  · exact n7260_0_0j4
  · exact n7260_0_0j5
  · exact n7260_0_0j6
  · exact n7260_0_0j7
  · exact n7260_0_0j8
  · exact n7260_0_0j9
  · exact n7260_0_0j10
private theorem n7261_0_0j0 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t0
private theorem n7261_0_0j1 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t1
private theorem n7261_0_0j2 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t2
private theorem n7261_0_0j3 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t3
private theorem n7261_0_0j5 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t5
private theorem n7261_0_0j6 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7261_0_0v (fun _ => activeSpan131) n7261_0_0t6
private theorem n7261_0_0j7 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t7
private theorem n7261_0_0j8 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t8
private theorem n7261_0_0j9 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7261_0_0v (by simp) n7261_0_0t9
private theorem n7261_0_0j4 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7261_valid endpointValue7262_valid endpointPass7261_4
private theorem n7261_0_0j10 : SpanFeatureComponent (atomOwner ⟨7261,by decide⟩) 131 (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7261_valid endpointValue7262_valid endpointPass7261_10
theorem atomReplay7261 : Numerics.SpanFeatureBounds (atomOwner ⟨7261,by decide⟩) (atomSpan ⟨7261,by decide⟩) (atomLeft ⟨7261,by decide⟩) (atomRight ⟨7261,by decide⟩) := by
  have hs : atomSpan ⟨7261,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7261,by decide⟩ = (⟨3732106807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7261,by decide⟩ = (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7261_0_0j0
  · exact n7261_0_0j1
  · exact n7261_0_0j2
  · exact n7261_0_0j3
  · exact n7261_0_0j4
  · exact n7261_0_0j5
  · exact n7261_0_0j6
  · exact n7261_0_0j7
  · exact n7261_0_0j8
  · exact n7261_0_0j9
  · exact n7261_0_0j10
private theorem n7262_0_0j0 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t0
private theorem n7262_0_0j1 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t1
private theorem n7262_0_0j2 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t2
private theorem n7262_0_0j3 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t3
private theorem n7262_0_0j5 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t5
private theorem n7262_0_0j6 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7262_0_0v (fun _ => activeSpan131) n7262_0_0t6
private theorem n7262_0_0j7 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t7
private theorem n7262_0_0j8 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t8
private theorem n7262_0_0j9 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7262_0_0v (by simp) n7262_0_0t9
private theorem n7262_0_0j4 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7262_valid endpointValue7263_valid endpointPass7262_4
private theorem n7262_0_0j10 : SpanFeatureComponent (atomOwner ⟨7262,by decide⟩) 131 (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) (⟨17278673,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7262_valid endpointValue7263_valid endpointPass7262_10
theorem atomReplay7262 : Numerics.SpanFeatureBounds (atomOwner ⟨7262,by decide⟩) (atomSpan ⟨7262,by decide⟩) (atomLeft ⟨7262,by decide⟩) (atomRight ⟨7262,by decide⟩) := by
  have hs : atomSpan ⟨7262,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7262,by decide⟩ = (⟨29857201237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7262,by decide⟩ = (⟨17278673,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7262_0_0j0
  · exact n7262_0_0j1
  · exact n7262_0_0j2
  · exact n7262_0_0j3
  · exact n7262_0_0j4
  · exact n7262_0_0j5
  · exact n7262_0_0j6
  · exact n7262_0_0j7
  · exact n7262_0_0j8
  · exact n7262_0_0j9
  · exact n7262_0_0j10
private theorem n7263_0_0j0 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t0
private theorem n7263_0_0j1 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t1
private theorem n7263_0_0j2 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t2
private theorem n7263_0_0j3 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t3
private theorem n7263_0_0j5 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t5
private theorem n7263_0_0j6 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7263_0_0v (fun _ => activeSpan131) n7263_0_0t6
private theorem n7263_0_0j7 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t7
private theorem n7263_0_0j8 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t8
private theorem n7263_0_0j9 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7263_0_0v (by simp) n7263_0_0t9
private theorem n7263_0_0j4 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7263_valid endpointValue7264_valid endpointPass7263_4
private theorem n7263_0_0j10 : SpanFeatureComponent (atomOwner ⟨7263,by decide⟩) 131 (⟨17278673,26214400,by decide,by decide⟩ : ℚ) (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7263_valid endpointValue7264_valid endpointPass7263_10
theorem atomReplay7263 : Numerics.SpanFeatureBounds (atomOwner ⟨7263,by decide⟩) (atomSpan ⟨7263,by decide⟩) (atomLeft ⟨7263,by decide⟩) (atomRight ⟨7263,by decide⟩) := by
  have hs : atomSpan ⟨7263,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7263,by decide⟩ = (⟨17278673,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7263,by decide⟩ = (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7263_0_0j0
  · exact n7263_0_0j1
  · exact n7263_0_0j2
  · exact n7263_0_0j3
  · exact n7263_0_0j4
  · exact n7263_0_0j5
  · exact n7263_0_0j6
  · exact n7263_0_0j7
  · exact n7263_0_0j8
  · exact n7263_0_0j9
  · exact n7263_0_0j10

theorem replayPart226 : CoversIndices AtomReplayed 7232 7264 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7232 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7232
  · intro h
    exact atomReplay7233
  · intro h
    exact atomReplay7234
  · intro h
    exact atomReplay7235
  · intro h
    exact atomReplay7236
  · intro h
    exact atomReplay7237
  · intro h
    exact atomReplay7238
  · intro h
    exact atomReplay7239
  · intro h
    exact atomReplay7240
  · intro h
    exact atomReplay7241
  · intro h
    exact atomReplay7242
  · intro h
    exact atomReplay7243
  · intro h
    exact atomReplay7244
  · intro h
    exact atomReplay7245
  · intro h
    exact atomReplay7246
  · intro h
    exact atomReplay7247
  · intro h
    exact atomReplay7248
  · intro h
    exact atomReplay7249
  · intro h
    exact atomReplay7250
  · intro h
    exact atomReplay7251
  · intro h
    exact atomReplay7252
  · intro h
    exact atomReplay7253
  · intro h
    exact atomReplay7254
  · intro h
    exact atomReplay7255
  · intro h
    exact atomReplay7256
  · intro h
    exact atomReplay7257
  · intro h
    exact atomReplay7258
  · intro h
    exact atomReplay7259
  · intro h
    exact atomReplay7260
  · intro h
    exact atomReplay7261
  · intro h
    exact atomReplay7262
  · intro h
    exact atomReplay7263
end Frankl.CertificateFeature
