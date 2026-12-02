import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part307
import Frankl.CertificateFeatureReplay.Part305
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9824_0_0j0 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t0
private theorem n9824_0_0j1 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t1
private theorem n9824_0_0j2 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t2
private theorem n9824_0_0j3 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t3
private theorem n9824_0_0j5 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t5
private theorem n9824_0_0j6 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9824_0_0v (fun _ => activeSpan136) n9824_0_0t6
private theorem n9824_0_0j7 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t7
private theorem n9824_0_0j8 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t8
private theorem n9824_0_0j9 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9824_0_0v (by simp) n9824_0_0t9
private theorem n9824_0_0j4 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9824_valid endpointValue9825_valid endpointPass9824_4
private theorem n9824_0_0j10 : SpanFeatureComponent (atomOwner ⟨9824,by decide⟩) 136 (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) (⟨481870223,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9824_valid endpointValue9825_valid endpointPass9824_10
theorem atomReplay9824 : Numerics.SpanFeatureBounds (atomOwner ⟨9824,by decide⟩) (atomSpan ⟨9824,by decide⟩) (atomLeft ⟨9824,by decide⟩) (atomRight ⟨9824,by decide⟩) := by
  have hs : atomSpan ⟨9824,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9824,by decide⟩ = (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9824,by decide⟩ = (⟨481870223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9824_0_0j0
  · exact n9824_0_0j1
  · exact n9824_0_0j2
  · exact n9824_0_0j3
  · exact n9824_0_0j4
  · exact n9824_0_0j5
  · exact n9824_0_0j6
  · exact n9824_0_0j7
  · exact n9824_0_0j8
  · exact n9824_0_0j9
  · exact n9824_0_0j10
private theorem n9825_0_0j0 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t0
private theorem n9825_0_0j1 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t1
private theorem n9825_0_0j2 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t2
private theorem n9825_0_0j3 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t3
private theorem n9825_0_0j5 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t5
private theorem n9825_0_0j6 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9825_0_0v (fun _ => activeSpan136) n9825_0_0t6
private theorem n9825_0_0j7 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t7
private theorem n9825_0_0j8 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t8
private theorem n9825_0_0j9 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9825_0_0v (by simp) n9825_0_0t9
private theorem n9825_0_0j4 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9825_valid endpointValue9826_valid endpointPass9825_4
private theorem n9825_0_0j10 : SpanFeatureComponent (atomOwner ⟨9825,by decide⟩) 136 (⟨481870223,707788800,by decide,by decide⟩ : ℚ) (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9825_valid endpointValue9826_valid endpointPass9825_10
theorem atomReplay9825 : Numerics.SpanFeatureBounds (atomOwner ⟨9825,by decide⟩) (atomSpan ⟨9825,by decide⟩) (atomLeft ⟨9825,by decide⟩) (atomRight ⟨9825,by decide⟩) := by
  have hs : atomSpan ⟨9825,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9825,by decide⟩ = (⟨481870223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9825,by decide⟩ = (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9825_0_0j0
  · exact n9825_0_0j1
  · exact n9825_0_0j2
  · exact n9825_0_0j3
  · exact n9825_0_0j4
  · exact n9825_0_0j5
  · exact n9825_0_0j6
  · exact n9825_0_0j7
  · exact n9825_0_0j8
  · exact n9825_0_0j9
  · exact n9825_0_0j10
private theorem n9826_0_0j0 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t0
private theorem n9826_0_0j1 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t1
private theorem n9826_0_0j2 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t2
private theorem n9826_0_0j3 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t3
private theorem n9826_0_0j5 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t5
private theorem n9826_0_0j6 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9826_0_0v (fun _ => activeSpan136) n9826_0_0t6
private theorem n9826_0_0j7 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t7
private theorem n9826_0_0j8 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t8
private theorem n9826_0_0j9 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9826_0_0v (by simp) n9826_0_0t9
private theorem n9826_0_0j4 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9826_valid endpointValue9827_valid endpointPass9826_4
private theorem n9826_0_0j10 : SpanFeatureComponent (atomOwner ⟨9826,by decide⟩) 136 (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) (⟨142779487,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9826_valid endpointValue9827_valid endpointPass9826_10
theorem atomReplay9826 : Numerics.SpanFeatureBounds (atomOwner ⟨9826,by decide⟩) (atomSpan ⟨9826,by decide⟩) (atomLeft ⟨9826,by decide⟩) (atomRight ⟨9826,by decide⟩) := by
  have hs : atomSpan ⟨9826,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9826,by decide⟩ = (⟨30840031171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9826,by decide⟩ = (⟨142779487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9826_0_0j0
  · exact n9826_0_0j1
  · exact n9826_0_0j2
  · exact n9826_0_0j3
  · exact n9826_0_0j4
  · exact n9826_0_0j5
  · exact n9826_0_0j6
  · exact n9826_0_0j7
  · exact n9826_0_0j8
  · exact n9826_0_0j9
  · exact n9826_0_0j10
private theorem n9827_0_0j0 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t0
private theorem n9827_0_0j1 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t1
private theorem n9827_0_0j2 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t2
private theorem n9827_0_0j3 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t3
private theorem n9827_0_0j5 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t5
private theorem n9827_0_0j6 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9827_0_0v (fun _ => activeSpan136) n9827_0_0t6
private theorem n9827_0_0j7 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t7
private theorem n9827_0_0j8 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t8
private theorem n9827_0_0j9 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9827_0_0v (by simp) n9827_0_0t9
private theorem n9827_0_0j4 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9827_valid endpointValue9828_valid endpointPass9827_4
private theorem n9827_0_0j10 : SpanFeatureComponent (atomOwner ⟨9827,by decide⟩) 136 (⟨142779487,209715200,by decide,by decide⟩ : ℚ) (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9827_valid endpointValue9828_valid endpointPass9827_10
theorem atomReplay9827 : Numerics.SpanFeatureBounds (atomOwner ⟨9827,by decide⟩) (atomSpan ⟨9827,by decide⟩) (atomLeft ⟨9827,by decide⟩) (atomRight ⟨9827,by decide⟩) := by
  have hs : atomSpan ⟨9827,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9827,by decide⟩ = (⟨142779487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9827,by decide⟩ = (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9827_0_0j0
  · exact n9827_0_0j1
  · exact n9827_0_0j2
  · exact n9827_0_0j3
  · exact n9827_0_0j4
  · exact n9827_0_0j5
  · exact n9827_0_0j6
  · exact n9827_0_0j7
  · exact n9827_0_0j8
  · exact n9827_0_0j9
  · exact n9827_0_0j10
private theorem n9828_0_0j0 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t0
private theorem n9828_0_0j1 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t1
private theorem n9828_0_0j2 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t2
private theorem n9828_0_0j3 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t3
private theorem n9828_0_0j5 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t5
private theorem n9828_0_0j6 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9828_0_0v (fun _ => activeSpan136) n9828_0_0t6
private theorem n9828_0_0j7 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t7
private theorem n9828_0_0j8 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t8
private theorem n9828_0_0j9 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9828_0_0v (by simp) n9828_0_0t9
private theorem n9828_0_0j4 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9828_valid endpointValue9829_valid endpointPass9828_4
private theorem n9828_0_0j10 : SpanFeatureComponent (atomOwner ⟨9828,by decide⟩) 136 (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) (⟨60236423,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9828_valid endpointValue9829_valid endpointPass9828_10
theorem atomReplay9828 : Numerics.SpanFeatureBounds (atomOwner ⟨9828,by decide⟩) (atomSpan ⟨9828,by decide⟩) (atomLeft ⟨9828,by decide⟩) (atomRight ⟨9828,by decide⟩) := by
  have hs : atomSpan ⟨9828,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9828,by decide⟩ = (⟨30840708329,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9828,by decide⟩ = (⟨60236423,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9828_0_0j0
  · exact n9828_0_0j1
  · exact n9828_0_0j2
  · exact n9828_0_0j3
  · exact n9828_0_0j4
  · exact n9828_0_0j5
  · exact n9828_0_0j6
  · exact n9828_0_0j7
  · exact n9828_0_0j8
  · exact n9828_0_0j9
  · exact n9828_0_0j10
private theorem n9829_0_0j0 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t0
private theorem n9829_0_0j1 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t1
private theorem n9829_0_0j2 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t2
private theorem n9829_0_0j3 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t3
private theorem n9829_0_0j5 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t5
private theorem n9829_0_0j6 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9829_0_0v (fun _ => activeSpan136) n9829_0_0t6
private theorem n9829_0_0j7 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t7
private theorem n9829_0_0j8 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t8
private theorem n9829_0_0j9 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9829_0_0v (by simp) n9829_0_0t9
private theorem n9829_0_0j4 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9829_valid endpointValue9830_valid endpointPass9829_4
private theorem n9829_0_0j10 : SpanFeatureComponent (atomOwner ⟨9829,by decide⟩) 136 (⟨60236423,88473600,by decide,by decide⟩ : ℚ) (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9829_valid endpointValue9830_valid endpointPass9829_10
theorem atomReplay9829 : Numerics.SpanFeatureBounds (atomOwner ⟨9829,by decide⟩) (atomSpan ⟨9829,by decide⟩) (atomLeft ⟨9829,by decide⟩) (atomRight ⟨9829,by decide⟩) := by
  have hs : atomSpan ⟨9829,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9829,by decide⟩ = (⟨60236423,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9829,by decide⟩ = (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9829_0_0j0
  · exact n9829_0_0j1
  · exact n9829_0_0j2
  · exact n9829_0_0j3
  · exact n9829_0_0j4
  · exact n9829_0_0j5
  · exact n9829_0_0j6
  · exact n9829_0_0j7
  · exact n9829_0_0j8
  · exact n9829_0_0j9
  · exact n9829_0_0j10
private theorem n9830_0_0j0 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t0
private theorem n9830_0_0j1 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t1
private theorem n9830_0_0j2 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t2
private theorem n9830_0_0j3 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t3
private theorem n9830_0_0j5 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t5
private theorem n9830_0_0j6 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9830_0_0v (fun _ => activeSpan136) n9830_0_0t6
private theorem n9830_0_0j7 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t7
private theorem n9830_0_0j8 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t8
private theorem n9830_0_0j9 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9830_0_0v (by simp) n9830_0_0t9
private theorem n9830_0_0j4 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9830_valid endpointValue9831_valid endpointPass9830_4
private theorem n9830_0_0j10 : SpanFeatureComponent (atomOwner ⟨9830,by decide⟩) 136 (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9830_valid endpointValue9831_valid endpointPass9830_10
theorem atomReplay9830 : Numerics.SpanFeatureBounds (atomOwner ⟨9830,by decide⟩) (atomSpan ⟨9830,by decide⟩) (atomLeft ⟨9830,by decide⟩) (atomRight ⟨9830,by decide⟩) := by
  have hs : atomSpan ⟨9830,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9830,by decide⟩ = (⟨1142273701,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9830,by decide⟩ = (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9830_0_0j0
  · exact n9830_0_0j1
  · exact n9830_0_0j2
  · exact n9830_0_0j3
  · exact n9830_0_0j4
  · exact n9830_0_0j5
  · exact n9830_0_0j6
  · exact n9830_0_0j7
  · exact n9830_0_0j8
  · exact n9830_0_0j9
  · exact n9830_0_0j10
private theorem n9831_0_0j0 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t0
private theorem n9831_0_0j1 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t1
private theorem n9831_0_0j2 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t2
private theorem n9831_0_0j3 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t3
private theorem n9831_0_0j5 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t5
private theorem n9831_0_0j6 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9831_0_0v (fun _ => activeSpan136) n9831_0_0t6
private theorem n9831_0_0j7 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t7
private theorem n9831_0_0j8 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t8
private theorem n9831_0_0j9 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9831_0_0v (by simp) n9831_0_0t9
private theorem n9831_0_0j4 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9831_valid endpointValue9832_valid endpointPass9831_4
private theorem n9831_0_0j10 : SpanFeatureComponent (atomOwner ⟨9831,by decide⟩) 136 (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9831_valid endpointValue9832_valid endpointPass9831_10
theorem atomReplay9831 : Numerics.SpanFeatureBounds (atomOwner ⟨9831,by decide⟩) (atomSpan ⟨9831,by decide⟩) (atomLeft ⟨9831,by decide⟩) (atomRight ⟨9831,by decide⟩) := by
  have hs : atomSpan ⟨9831,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9831,by decide⟩ = (⟨3855216547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9831,by decide⟩ = (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9831_0_0j0
  · exact n9831_0_0j1
  · exact n9831_0_0j2
  · exact n9831_0_0j3
  · exact n9831_0_0j4
  · exact n9831_0_0j5
  · exact n9831_0_0j6
  · exact n9831_0_0j7
  · exact n9831_0_0j8
  · exact n9831_0_0j9
  · exact n9831_0_0j10
private theorem n9832_0_0j0 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t0
private theorem n9832_0_0j1 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t1
private theorem n9832_0_0j2 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t2
private theorem n9832_0_0j3 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t3
private theorem n9832_0_0j5 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t5
private theorem n9832_0_0j6 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9832_0_0v (fun _ => activeSpan136) n9832_0_0t6
private theorem n9832_0_0j7 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t7
private theorem n9832_0_0j8 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t8
private theorem n9832_0_0j9 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9832_0_0v (by simp) n9832_0_0t9
private theorem n9832_0_0j4 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9832_valid endpointValue9833_valid endpointPass9832_4
private theorem n9832_0_0j10 : SpanFeatureComponent (atomOwner ⟨9832,by decide⟩) 136 (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) (⟨17848623,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9832_valid endpointValue9833_valid endpointPass9832_10
theorem atomReplay9832 : Numerics.SpanFeatureBounds (atomOwner ⟨9832,by decide⟩) (atomSpan ⟨9832,by decide⟩) (atomLeft ⟨9832,by decide⟩) (atomRight ⟨9832,by decide⟩) := by
  have hs : atomSpan ⟨9832,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9832,by decide⟩ = (⟨30842075917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9832,by decide⟩ = (⟨17848623,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9832_0_0j0
  · exact n9832_0_0j1
  · exact n9832_0_0j2
  · exact n9832_0_0j3
  · exact n9832_0_0j4
  · exact n9832_0_0j5
  · exact n9832_0_0j6
  · exact n9832_0_0j7
  · exact n9832_0_0j8
  · exact n9832_0_0j9
  · exact n9832_0_0j10
private theorem n9833_0_0j0 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t0
private theorem n9833_0_0j1 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t1
private theorem n9833_0_0j2 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t2
private theorem n9833_0_0j3 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t3
private theorem n9833_0_0j5 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t5
private theorem n9833_0_0j6 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9833_0_0v (fun _ => activeSpan136) n9833_0_0t6
private theorem n9833_0_0j7 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t7
private theorem n9833_0_0j8 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t8
private theorem n9833_0_0j9 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9833_0_0v (by simp) n9833_0_0t9
private theorem n9833_0_0j4 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9833_valid endpointValue9834_valid endpointPass9833_4
private theorem n9833_0_0j10 : SpanFeatureComponent (atomOwner ⟨9833,by decide⟩) 136 (⟨17848623,26214400,by decide,by decide⟩ : ℚ) (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9833_valid endpointValue9834_valid endpointPass9833_10
theorem atomReplay9833 : Numerics.SpanFeatureBounds (atomOwner ⟨9833,by decide⟩) (atomSpan ⟨9833,by decide⟩) (atomLeft ⟨9833,by decide⟩) (atomRight ⟨9833,by decide⟩) := by
  have hs : atomSpan ⟨9833,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9833,by decide⟩ = (⟨17848623,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9833,by decide⟩ = (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9833_0_0j0
  · exact n9833_0_0j1
  · exact n9833_0_0j2
  · exact n9833_0_0j3
  · exact n9833_0_0j4
  · exact n9833_0_0j5
  · exact n9833_0_0j6
  · exact n9833_0_0j7
  · exact n9833_0_0j8
  · exact n9833_0_0j9
  · exact n9833_0_0j10
private theorem n9834_0_0j0 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t0
private theorem n9834_0_0j1 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t1
private theorem n9834_0_0j2 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t2
private theorem n9834_0_0j3 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t3
private theorem n9834_0_0j5 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t5
private theorem n9834_0_0j6 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9834_0_0v (fun _ => activeSpan136) n9834_0_0t6
private theorem n9834_0_0j7 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t7
private theorem n9834_0_0j8 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t8
private theorem n9834_0_0j9 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9834_0_0v (by simp) n9834_0_0t9
private theorem n9834_0_0j4 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9834_valid endpointValue9835_valid endpointPass9834_4
private theorem n9834_0_0j10 : SpanFeatureComponent (atomOwner ⟨9834,by decide⟩) 136 (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9834_valid endpointValue9835_valid endpointPass9834_10
theorem atomReplay9834 : Numerics.SpanFeatureBounds (atomOwner ⟨9834,by decide⟩) (atomSpan ⟨9834,by decide⟩) (atomLeft ⟨9834,by decide⟩) (atomRight ⟨9834,by decide⟩) := by
  have hs : atomSpan ⟨9834,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9834,by decide⟩ = (⟨30842766251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9834,by decide⟩ = (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9834_0_0j0
  · exact n9834_0_0j1
  · exact n9834_0_0j2
  · exact n9834_0_0j3
  · exact n9834_0_0j4
  · exact n9834_0_0j5
  · exact n9834_0_0j6
  · exact n9834_0_0j7
  · exact n9834_0_0j8
  · exact n9834_0_0j9
  · exact n9834_0_0j10
private theorem n9835_0_0j0 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t0
private theorem n9835_0_0j1 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t1
private theorem n9835_0_0j2 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t2
private theorem n9835_0_0j3 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t3
private theorem n9835_0_0j5 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t5
private theorem n9835_0_0j6 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9835_0_0v (fun _ => activeSpan136) n9835_0_0t6
private theorem n9835_0_0j7 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t7
private theorem n9835_0_0j8 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t8
private theorem n9835_0_0j9 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9835_0_0v (by simp) n9835_0_0t9
private theorem n9835_0_0j4 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9835_valid endpointValue9836_valid endpointPass9835_4
private theorem n9835_0_0j10 : SpanFeatureComponent (atomOwner ⟨9835,by decide⟩) 136 (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9835_valid endpointValue9836_valid endpointPass9835_10
theorem atomReplay9835 : Numerics.SpanFeatureBounds (atomOwner ⟨9835,by decide⟩) (atomSpan ⟨9835,by decide⟩) (atomLeft ⟨9835,by decide⟩) (atomRight ⟨9835,by decide⟩) := by
  have hs : atomSpan ⟨9835,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9835,by decide⟩ = (⟨3855389129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9835,by decide⟩ = (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9835_0_0j0
  · exact n9835_0_0j1
  · exact n9835_0_0j2
  · exact n9835_0_0j3
  · exact n9835_0_0j4
  · exact n9835_0_0j5
  · exact n9835_0_0j6
  · exact n9835_0_0j7
  · exact n9835_0_0j8
  · exact n9835_0_0j9
  · exact n9835_0_0j10
private theorem n9836_0_0j0 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t0
private theorem n9836_0_0j1 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t1
private theorem n9836_0_0j2 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t2
private theorem n9836_0_0j3 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t3
private theorem n9836_0_0j5 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t5
private theorem n9836_0_0j6 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9836_0_0v (fun _ => activeSpan136) n9836_0_0t6
private theorem n9836_0_0j7 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t7
private theorem n9836_0_0j8 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t8
private theorem n9836_0_0j9 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9836_0_0v (by simp) n9836_0_0t9
private theorem n9836_0_0j4 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9836_valid endpointValue9837_valid endpointPass9836_4
private theorem n9836_0_0j10 : SpanFeatureComponent (atomOwner ⟨9836,by decide⟩) 136 (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) (⟨7530227,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9836_valid endpointValue9837_valid endpointPass9836_10
theorem atomReplay9836 : Numerics.SpanFeatureBounds (atomOwner ⟨9836,by decide⟩) (atomSpan ⟨9836,by decide⟩) (atomLeft ⟨9836,by decide⟩) (atomRight ⟨9836,by decide⟩) := by
  have hs : atomSpan ⟨9836,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9836,by decide⟩ = (⟨1142350403,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9836,by decide⟩ = (⟨7530227,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9836_0_0j0
  · exact n9836_0_0j1
  · exact n9836_0_0j2
  · exact n9836_0_0j3
  · exact n9836_0_0j4
  · exact n9836_0_0j5
  · exact n9836_0_0j6
  · exact n9836_0_0j7
  · exact n9836_0_0j8
  · exact n9836_0_0j9
  · exact n9836_0_0j10
private theorem n9837_0_0j0 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t0
private theorem n9837_0_0j1 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t1
private theorem n9837_0_0j2 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t2
private theorem n9837_0_0j3 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t3
private theorem n9837_0_0j5 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t5
private theorem n9837_0_0j6 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9837_0_0v (fun _ => activeSpan136) n9837_0_0t6
private theorem n9837_0_0j7 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t7
private theorem n9837_0_0j8 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t8
private theorem n9837_0_0j9 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9837_0_0v (by simp) n9837_0_0t9
private theorem n9837_0_0j4 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9837_valid endpointValue9838_valid endpointPass9837_4
private theorem n9837_0_0j10 : SpanFeatureComponent (atomOwner ⟨9837,by decide⟩) 136 (⟨7530227,11059200,by decide,by decide⟩ : ℚ) (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9837_valid endpointValue9838_valid endpointPass9837_10
theorem atomReplay9837 : Numerics.SpanFeatureBounds (atomOwner ⟨9837,by decide⟩) (atomSpan ⟨9837,by decide⟩) (atomLeft ⟨9837,by decide⟩) (atomRight ⟨9837,by decide⟩) := by
  have hs : atomSpan ⟨9837,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9837,by decide⟩ = (⟨7530227,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9837,by decide⟩ = (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9837_0_0j0
  · exact n9837_0_0j1
  · exact n9837_0_0j2
  · exact n9837_0_0j3
  · exact n9837_0_0j4
  · exact n9837_0_0j5
  · exact n9837_0_0j6
  · exact n9837_0_0j7
  · exact n9837_0_0j8
  · exact n9837_0_0j9
  · exact n9837_0_0j10
private theorem n9838_0_0j0 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t0
private theorem n9838_0_0j1 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t1
private theorem n9838_0_0j2 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t2
private theorem n9838_0_0j3 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t3
private theorem n9838_0_0j5 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t5
private theorem n9838_0_0j6 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9838_0_0v (fun _ => activeSpan136) n9838_0_0t6
private theorem n9838_0_0j7 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t7
private theorem n9838_0_0j8 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t8
private theorem n9838_0_0j9 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9838_0_0v (by simp) n9838_0_0t9
private theorem n9838_0_0j4 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9838_valid endpointValue9839_valid endpointPass9838_4
private theorem n9838_0_0j10 : SpanFeatureComponent (atomOwner ⟨9838,by decide⟩) 136 (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) (⟨142798661,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9838_valid endpointValue9839_valid endpointPass9838_10
theorem atomReplay9838 : Numerics.SpanFeatureBounds (atomOwner ⟨9838,by decide⟩) (atomSpan ⟨9838,by decide⟩) (atomLeft ⟨9838,by decide⟩) (atomRight ⟨9838,by decide⟩) := by
  have hs : atomSpan ⟨9838,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9838,by decide⟩ = (⟨30844159759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9838,by decide⟩ = (⟨142798661,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9838_0_0j0
  · exact n9838_0_0j1
  · exact n9838_0_0j2
  · exact n9838_0_0j3
  · exact n9838_0_0j4
  · exact n9838_0_0j5
  · exact n9838_0_0j6
  · exact n9838_0_0j7
  · exact n9838_0_0j8
  · exact n9838_0_0j9
  · exact n9838_0_0j10
private theorem n9839_0_0j0 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t0
private theorem n9839_0_0j1 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t1
private theorem n9839_0_0j2 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t2
private theorem n9839_0_0j3 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t3
private theorem n9839_0_0j5 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t5
private theorem n9839_0_0j6 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9839_0_0v (fun _ => activeSpan136) n9839_0_0t6
private theorem n9839_0_0j7 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t7
private theorem n9839_0_0j8 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t8
private theorem n9839_0_0j9 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9839_0_0v (by simp) n9839_0_0t9
private theorem n9839_0_0j4 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9839_valid endpointValue9840_valid endpointPass9839_4
private theorem n9839_0_0j10 : SpanFeatureComponent (atomOwner ⟨9839,by decide⟩) 136 (⟨142798661,209715200,by decide,by decide⟩ : ℚ) (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9839_valid endpointValue9840_valid endpointPass9839_10
theorem atomReplay9839 : Numerics.SpanFeatureBounds (atomOwner ⟨9839,by decide⟩) (atomSpan ⟨9839,by decide⟩) (atomLeft ⟨9839,by decide⟩) (atomRight ⟨9839,by decide⟩) := by
  have hs : atomSpan ⟨9839,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9839,by decide⟩ = (⟨142798661,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9839,by decide⟩ = (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9839_0_0j0
  · exact n9839_0_0j1
  · exact n9839_0_0j2
  · exact n9839_0_0j3
  · exact n9839_0_0j4
  · exact n9839_0_0j5
  · exact n9839_0_0j6
  · exact n9839_0_0j7
  · exact n9839_0_0j8
  · exact n9839_0_0j9
  · exact n9839_0_0j10
private theorem n9840_0_0j0 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t0
private theorem n9840_0_0j1 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t1
private theorem n9840_0_0j2 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t2
private theorem n9840_0_0j3 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t3
private theorem n9840_0_0j5 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t5
private theorem n9840_0_0j6 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9840_0_0v (fun _ => activeSpan136) n9840_0_0t6
private theorem n9840_0_0j7 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t7
private theorem n9840_0_0j8 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t8
private theorem n9840_0_0j9 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9840_0_0v (by simp) n9840_0_0t9
private theorem n9840_0_0j4 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9840_valid endpointValue9841_valid endpointPass9840_4
private theorem n9840_0_0j10 : SpanFeatureComponent (atomOwner ⟨9840,by decide⟩) 136 (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) (⟨481956499,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9840_valid endpointValue9841_valid endpointPass9840_10
theorem atomReplay9840 : Numerics.SpanFeatureBounds (atomOwner ⟨9840,by decide⟩) (atomSpan ⟨9840,by decide⟩) (atomLeft ⟨9840,by decide⟩) (atomRight ⟨9840,by decide⟩) := by
  have hs : atomSpan ⟨9840,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9840,by decide⟩ = (⟨30844862837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9840,by decide⟩ = (⟨481956499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9840_0_0j0
  · exact n9840_0_0j1
  · exact n9840_0_0j2
  · exact n9840_0_0j3
  · exact n9840_0_0j4
  · exact n9840_0_0j5
  · exact n9840_0_0j6
  · exact n9840_0_0j7
  · exact n9840_0_0j8
  · exact n9840_0_0j9
  · exact n9840_0_0j10
private theorem n9841_0_0j0 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t0
private theorem n9841_0_0j1 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t1
private theorem n9841_0_0j2 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t2
private theorem n9841_0_0j3 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t3
private theorem n9841_0_0j5 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t5
private theorem n9841_0_0j6 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9841_0_0v (fun _ => activeSpan136) n9841_0_0t6
private theorem n9841_0_0j7 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t7
private theorem n9841_0_0j8 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t8
private theorem n9841_0_0j9 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9841_0_0v (by simp) n9841_0_0t9
private theorem n9841_0_0j4 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9841_valid endpointValue9842_valid endpointPass9841_4
private theorem n9841_0_0j10 : SpanFeatureComponent (atomOwner ⟨9841,by decide⟩) 136 (⟨481956499,707788800,by decide,by decide⟩ : ℚ) (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9841_valid endpointValue9842_valid endpointPass9841_10
theorem atomReplay9841 : Numerics.SpanFeatureBounds (atomOwner ⟨9841,by decide⟩) (atomSpan ⟨9841,by decide⟩) (atomLeft ⟨9841,by decide⟩) (atomRight ⟨9841,by decide⟩) := by
  have hs : atomSpan ⟨9841,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9841,by decide⟩ = (⟨481956499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9841,by decide⟩ = (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9841_0_0j0
  · exact n9841_0_0j1
  · exact n9841_0_0j2
  · exact n9841_0_0j3
  · exact n9841_0_0j4
  · exact n9841_0_0j5
  · exact n9841_0_0j6
  · exact n9841_0_0j7
  · exact n9841_0_0j8
  · exact n9841_0_0j9
  · exact n9841_0_0j10
private theorem n9842_0_0j0 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t0
private theorem n9842_0_0j1 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t1
private theorem n9842_0_0j2 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t2
private theorem n9842_0_0j3 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t3
private theorem n9842_0_0j5 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t5
private theorem n9842_0_0j6 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9842_0_0v (fun _ => activeSpan136) n9842_0_0t6
private theorem n9842_0_0j7 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t7
private theorem n9842_0_0j8 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t8
private theorem n9842_0_0j9 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9842_0_0v (by simp) n9842_0_0t9
private theorem n9842_0_0j4 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9842_valid endpointValue9843_valid endpointPass9842_4
private theorem n9842_0_0j10 : SpanFeatureComponent (atomOwner ⟨9842,by decide⟩) 136 (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9842_valid endpointValue9843_valid endpointPass9842_10
theorem atomReplay9842 : Numerics.SpanFeatureBounds (atomOwner ⟨9842,by decide⟩) (atomSpan ⟨9842,by decide⟩) (atomLeft ⟨9842,by decide⟩) (atomRight ⟨9842,by decide⟩) := by
  have hs : atomSpan ⟨9842,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9842,by decide⟩ = (⟨1142428521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9842,by decide⟩ = (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9842_0_0j0
  · exact n9842_0_0j1
  · exact n9842_0_0j2
  · exact n9842_0_0j3
  · exact n9842_0_0j4
  · exact n9842_0_0j5
  · exact n9842_0_0j6
  · exact n9842_0_0j7
  · exact n9842_0_0j8
  · exact n9842_0_0j9
  · exact n9842_0_0j10
private theorem n9843_0_0j0 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t0
private theorem n9843_0_0j1 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t1
private theorem n9843_0_0j2 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t2
private theorem n9843_0_0j3 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t3
private theorem n9843_0_0j5 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t5
private theorem n9843_0_0j6 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9843_0_0v (fun _ => activeSpan136) n9843_0_0t6
private theorem n9843_0_0j7 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t7
private theorem n9843_0_0j8 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t8
private theorem n9843_0_0j9 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9843_0_0v (by simp) n9843_0_0t9
private theorem n9843_0_0j4 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9843_valid endpointValue9844_valid endpointPass9843_4
private theorem n9843_0_0j10 : SpanFeatureComponent (atomOwner ⟨9843,by decide⟩) 136 (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9843_valid endpointValue9844_valid endpointPass9843_10
theorem atomReplay9843 : Numerics.SpanFeatureBounds (atomOwner ⟨9843,by decide⟩) (atomSpan ⟨9843,by decide⟩) (atomLeft ⟨9843,by decide⟩) (atomRight ⟨9843,by decide⟩) := by
  have hs : atomSpan ⟨9843,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9843,by decide⟩ = (⟨3855740653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9843,by decide⟩ = (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9843_0_0j0
  · exact n9843_0_0j1
  · exact n9843_0_0j2
  · exact n9843_0_0j3
  · exact n9843_0_0j4
  · exact n9843_0_0j5
  · exact n9843_0_0j6
  · exact n9843_0_0j7
  · exact n9843_0_0j8
  · exact n9843_0_0j9
  · exact n9843_0_0j10
private theorem n9844_0_0j0 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t0
private theorem n9844_0_0j1 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t1
private theorem n9844_0_0j2 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t2
private theorem n9844_0_0j3 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t3
private theorem n9844_0_0j5 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t5
private theorem n9844_0_0j6 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9844_0_0v (fun _ => activeSpan136) n9844_0_0t6
private theorem n9844_0_0j7 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t7
private theorem n9844_0_0j8 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t8
private theorem n9844_0_0j9 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9844_0_0v (by simp) n9844_0_0t9
private theorem n9844_0_0j4 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9844_valid endpointValue9845_valid endpointPass9844_4
private theorem n9844_0_0j10 : SpanFeatureComponent (atomOwner ⟨9844,by decide⟩) 136 (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) (⟨2231383,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9844_valid endpointValue9845_valid endpointPass9844_10
theorem atomReplay9844 : Numerics.SpanFeatureBounds (atomOwner ⟨9844,by decide⟩) (atomSpan ⟨9844,by decide⟩) (atomLeft ⟨9844,by decide⟩) (atomRight ⟨9844,by decide⟩) := by
  have hs : atomSpan ⟨9844,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9844,by decide⟩ = (⟨30846281401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9844,by decide⟩ = (⟨2231383,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9844_0_0j0
  · exact n9844_0_0j1
  · exact n9844_0_0j2
  · exact n9844_0_0j3
  · exact n9844_0_0j4
  · exact n9844_0_0j5
  · exact n9844_0_0j6
  · exact n9844_0_0j7
  · exact n9844_0_0j8
  · exact n9844_0_0j9
  · exact n9844_0_0j10
private theorem n9845_0_0j0 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t0
private theorem n9845_0_0j1 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t1
private theorem n9845_0_0j2 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t2
private theorem n9845_0_0j3 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t3
private theorem n9845_0_0j5 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t5
private theorem n9845_0_0j6 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9845_0_0v (fun _ => activeSpan136) n9845_0_0t6
private theorem n9845_0_0j7 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t7
private theorem n9845_0_0j8 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t8
private theorem n9845_0_0j9 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9845_0_0v (by simp) n9845_0_0t9
private theorem n9845_0_0j4 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9845_valid endpointValue9846_valid endpointPass9845_4
private theorem n9845_0_0j10 : SpanFeatureComponent (atomOwner ⟨9845,by decide⟩) 136 (⟨2231383,3276800,by decide,by decide⟩ : ℚ) (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9845_valid endpointValue9846_valid endpointPass9845_10
theorem atomReplay9845 : Numerics.SpanFeatureBounds (atomOwner ⟨9845,by decide⟩) (atomSpan ⟨9845,by decide⟩) (atomLeft ⟨9845,by decide⟩) (atomRight ⟨9845,by decide⟩) := by
  have hs : atomSpan ⟨9845,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9845,by decide⟩ = (⟨2231383,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9845,by decide⟩ = (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9845_0_0j0
  · exact n9845_0_0j1
  · exact n9845_0_0j2
  · exact n9845_0_0j3
  · exact n9845_0_0j4
  · exact n9845_0_0j5
  · exact n9845_0_0j6
  · exact n9845_0_0j7
  · exact n9845_0_0j8
  · exact n9845_0_0j9
  · exact n9845_0_0j10
private theorem n9846_0_0j0 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t0
private theorem n9846_0_0j1 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t1
private theorem n9846_0_0j2 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t2
private theorem n9846_0_0j3 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t3
private theorem n9846_0_0j5 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t5
private theorem n9846_0_0j6 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9846_0_0v (fun _ => activeSpan136) n9846_0_0t6
private theorem n9846_0_0j7 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t7
private theorem n9846_0_0j8 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t8
private theorem n9846_0_0j9 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9846_0_0v (by simp) n9846_0_0t9
private theorem n9846_0_0j4 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9846_valid endpointValue9847_valid endpointPass9846_4
private theorem n9846_0_0j10 : SpanFeatureComponent (atomOwner ⟨9846,by decide⟩) 136 (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9846_valid endpointValue9847_valid endpointPass9846_10
theorem atomReplay9846 : Numerics.SpanFeatureBounds (atomOwner ⟨9846,by decide⟩) (atomSpan ⟨9846,by decide⟩) (atomLeft ⟨9846,by decide⟩) (atomRight ⟨9846,by decide⟩) := by
  have hs : atomSpan ⟨9846,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9846,by decide⟩ = (⟨30846996791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9846,by decide⟩ = (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9846_0_0j0
  · exact n9846_0_0j1
  · exact n9846_0_0j2
  · exact n9846_0_0j3
  · exact n9846_0_0j4
  · exact n9846_0_0j5
  · exact n9846_0_0j6
  · exact n9846_0_0j7
  · exact n9846_0_0j8
  · exact n9846_0_0j9
  · exact n9846_0_0j10
private theorem n9847_0_0j0 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t0
private theorem n9847_0_0j1 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t1
private theorem n9847_0_0j2 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t2
private theorem n9847_0_0j3 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t3
private theorem n9847_0_0j5 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t5
private theorem n9847_0_0j6 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9847_0_0v (fun _ => activeSpan136) n9847_0_0t6
private theorem n9847_0_0j7 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t7
private theorem n9847_0_0j8 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t8
private theorem n9847_0_0j9 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9847_0_0v (by simp) n9847_0_0t9
private theorem n9847_0_0j4 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9847_valid endpointValue9848_valid endpointPass9847_4
private theorem n9847_0_0j10 : SpanFeatureComponent (atomOwner ⟨9847,by decide⟩) 136 (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9847_valid endpointValue9848_valid endpointPass9847_10
theorem atomReplay9847 : Numerics.SpanFeatureBounds (atomOwner ⟨9847,by decide⟩) (atomSpan ⟨9847,by decide⟩) (atomLeft ⟨9847,by decide⟩) (atomRight ⟨9847,by decide⟩) := by
  have hs : atomSpan ⟨9847,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9847,by decide⟩ = (⟨3855919499,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9847,by decide⟩ = (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9847_0_0j0
  · exact n9847_0_0j1
  · exact n9847_0_0j2
  · exact n9847_0_0j3
  · exact n9847_0_0j4
  · exact n9847_0_0j5
  · exact n9847_0_0j6
  · exact n9847_0_0j7
  · exact n9847_0_0j8
  · exact n9847_0_0j9
  · exact n9847_0_0j10
private theorem n9848_0_0j0 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t0
private theorem n9848_0_0j1 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t1
private theorem n9848_0_0j2 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t2
private theorem n9848_0_0j3 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t3
private theorem n9848_0_0j5 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t5
private theorem n9848_0_0j6 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9848_0_0v (fun _ => activeSpan136) n9848_0_0t6
private theorem n9848_0_0j7 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t7
private theorem n9848_0_0j8 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t8
private theorem n9848_0_0j9 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9848_0_0v (by simp) n9848_0_0t9
private theorem n9848_0_0j4 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9848_valid endpointValue9849_valid endpointPass9848_4
private theorem n9848_0_0j10 : SpanFeatureComponent (atomOwner ⟨9848,by decide⟩) 136 (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) (⟨482001209,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9848_valid endpointValue9849_valid endpointPass9848_10
theorem atomReplay9848 : Numerics.SpanFeatureBounds (atomOwner ⟨9848,by decide⟩) (atomSpan ⟨9848,by decide⟩) (atomLeft ⟨9848,by decide⟩) (atomRight ⟨9848,by decide⟩) := by
  have hs : atomSpan ⟨9848,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9848,by decide⟩ = (⟨1142508007,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9848,by decide⟩ = (⟨482001209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9848_0_0j0
  · exact n9848_0_0j1
  · exact n9848_0_0j2
  · exact n9848_0_0j3
  · exact n9848_0_0j4
  · exact n9848_0_0j5
  · exact n9848_0_0j6
  · exact n9848_0_0j7
  · exact n9848_0_0j8
  · exact n9848_0_0j9
  · exact n9848_0_0j10
private theorem n9849_0_0j0 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t0
private theorem n9849_0_0j1 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t1
private theorem n9849_0_0j2 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t2
private theorem n9849_0_0j3 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t3
private theorem n9849_0_0j5 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t5
private theorem n9849_0_0j6 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9849_0_0v (fun _ => activeSpan136) n9849_0_0t6
private theorem n9849_0_0j7 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t7
private theorem n9849_0_0j8 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t8
private theorem n9849_0_0j9 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9849_0_0v (by simp) n9849_0_0t9
private theorem n9849_0_0j4 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9849_valid endpointValue9850_valid endpointPass9849_4
private theorem n9849_0_0j10 : SpanFeatureComponent (atomOwner ⟨9849,by decide⟩) 136 (⟨482001209,707788800,by decide,by decide⟩ : ℚ) (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9849_valid endpointValue9850_valid endpointPass9849_10
theorem atomReplay9849 : Numerics.SpanFeatureBounds (atomOwner ⟨9849,by decide⟩) (atomSpan ⟨9849,by decide⟩) (atomLeft ⟨9849,by decide⟩) (atomRight ⟨9849,by decide⟩) := by
  have hs : atomSpan ⟨9849,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9849,by decide⟩ = (⟨482001209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9849,by decide⟩ = (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9849_0_0j0
  · exact n9849_0_0j1
  · exact n9849_0_0j2
  · exact n9849_0_0j3
  · exact n9849_0_0j4
  · exact n9849_0_0j5
  · exact n9849_0_0j6
  · exact n9849_0_0j7
  · exact n9849_0_0j8
  · exact n9849_0_0j9
  · exact n9849_0_0j10
private theorem n9850_0_0j0 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t0
private theorem n9850_0_0j1 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t1
private theorem n9850_0_0j2 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t2
private theorem n9850_0_0j3 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t3
private theorem n9850_0_0j5 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t5
private theorem n9850_0_0j6 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9850_0_0v (fun _ => activeSpan136) n9850_0_0t6
private theorem n9850_0_0j7 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t7
private theorem n9850_0_0j8 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t8
private theorem n9850_0_0j9 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9850_0_0v (by simp) n9850_0_0t9
private theorem n9850_0_0j4 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9850_valid endpointValue9851_valid endpointPass9850_4
private theorem n9850_0_0j10 : SpanFeatureComponent (atomOwner ⟨9850,by decide⟩) 136 (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) (⟨142818531,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9850_valid endpointValue9851_valid endpointPass9850_10
theorem atomReplay9850 : Numerics.SpanFeatureBounds (atomOwner ⟨9850,by decide⟩) (atomSpan ⟨9850,by decide⟩) (atomLeft ⟨9850,by decide⟩) (atomRight ⟨9850,by decide⟩) := by
  have hs : atomSpan ⟨9850,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9850,by decide⟩ = (⟨30848439547,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9850,by decide⟩ = (⟨142818531,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9850_0_0j0
  · exact n9850_0_0j1
  · exact n9850_0_0j2
  · exact n9850_0_0j3
  · exact n9850_0_0j4
  · exact n9850_0_0j5
  · exact n9850_0_0j6
  · exact n9850_0_0j7
  · exact n9850_0_0j8
  · exact n9850_0_0j9
  · exact n9850_0_0j10
private theorem n9851_0_0j0 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t0
private theorem n9851_0_0j1 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t1
private theorem n9851_0_0j2 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t2
private theorem n9851_0_0j3 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t3
private theorem n9851_0_0j5 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t5
private theorem n9851_0_0j6 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9851_0_0v (fun _ => activeSpan136) n9851_0_0t6
private theorem n9851_0_0j7 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t7
private theorem n9851_0_0j8 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t8
private theorem n9851_0_0j9 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9851_0_0v (by simp) n9851_0_0t9
private theorem n9851_0_0j4 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9851_valid endpointValue9852_valid endpointPass9851_4
private theorem n9851_0_0j10 : SpanFeatureComponent (atomOwner ⟨9851,by decide⟩) 136 (⟨142818531,209715200,by decide,by decide⟩ : ℚ) (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9851_valid endpointValue9852_valid endpointPass9851_10
theorem atomReplay9851 : Numerics.SpanFeatureBounds (atomOwner ⟨9851,by decide⟩) (atomSpan ⟨9851,by decide⟩) (atomLeft ⟨9851,by decide⟩) (atomRight ⟨9851,by decide⟩) := by
  have hs : atomSpan ⟨9851,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9851,by decide⟩ = (⟨142818531,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9851,by decide⟩ = (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9851_0_0j0
  · exact n9851_0_0j1
  · exact n9851_0_0j2
  · exact n9851_0_0j3
  · exact n9851_0_0j4
  · exact n9851_0_0j5
  · exact n9851_0_0j6
  · exact n9851_0_0j7
  · exact n9851_0_0j8
  · exact n9851_0_0j9
  · exact n9851_0_0j10
private theorem n9852_0_0j0 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t0
private theorem n9852_0_0j1 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t1
private theorem n9852_0_0j2 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t2
private theorem n9852_0_0j3 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t3
private theorem n9852_0_0j5 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t5
private theorem n9852_0_0j6 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9852_0_0v (fun _ => activeSpan136) n9852_0_0t6
private theorem n9852_0_0j7 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t7
private theorem n9852_0_0j8 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t8
private theorem n9852_0_0j9 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9852_0_0v (by simp) n9852_0_0t9
private theorem n9852_0_0j4 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9852_valid endpointValue9853_valid endpointPass9852_4
private theorem n9852_0_0j10 : SpanFeatureComponent (atomOwner ⟨9852,by decide⟩) 136 (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) (⟨941453,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9852_valid endpointValue9853_valid endpointPass9852_10
theorem atomReplay9852 : Numerics.SpanFeatureBounds (atomOwner ⟨9852,by decide⟩) (atomSpan ⟨9852,by decide⟩) (atomLeft ⟨9852,by decide⟩) (atomRight ⟨9852,by decide⟩) := by
  have hs : atomSpan ⟨9852,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9852,by decide⟩ = (⟨30849166817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9852,by decide⟩ = (⟨941453,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9852_0_0j0
  · exact n9852_0_0j1
  · exact n9852_0_0j2
  · exact n9852_0_0j3
  · exact n9852_0_0j4
  · exact n9852_0_0j5
  · exact n9852_0_0j6
  · exact n9852_0_0j7
  · exact n9852_0_0j8
  · exact n9852_0_0j9
  · exact n9852_0_0j10
private theorem n9853_0_0j0 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t0
private theorem n9853_0_0j1 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t1
private theorem n9853_0_0j2 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t2
private theorem n9853_0_0j3 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t3
private theorem n9853_0_0j5 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t5
private theorem n9853_0_0j6 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9853_0_0v (fun _ => activeSpan136) n9853_0_0t6
private theorem n9853_0_0j7 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t7
private theorem n9853_0_0j8 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t8
private theorem n9853_0_0j9 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9853_0_0v (by simp) n9853_0_0t9
private theorem n9853_0_0j4 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9853_valid endpointValue9854_valid endpointPass9853_4
private theorem n9853_0_0j10 : SpanFeatureComponent (atomOwner ⟨9853,by decide⟩) 136 (⟨941453,1382400,by decide,by decide⟩ : ℚ) (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9853_valid endpointValue9854_valid endpointPass9853_10
theorem atomReplay9853 : Numerics.SpanFeatureBounds (atomOwner ⟨9853,by decide⟩) (atomSpan ⟨9853,by decide⟩) (atomLeft ⟨9853,by decide⟩) (atomRight ⟨9853,by decide⟩) := by
  have hs : atomSpan ⟨9853,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9853,by decide⟩ = (⟨941453,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9853,by decide⟩ = (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9853_0_0j0
  · exact n9853_0_0j1
  · exact n9853_0_0j2
  · exact n9853_0_0j3
  · exact n9853_0_0j4
  · exact n9853_0_0j5
  · exact n9853_0_0j6
  · exact n9853_0_0j7
  · exact n9853_0_0j8
  · exact n9853_0_0j9
  · exact n9853_0_0j10
private theorem n9854_0_0j0 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t0
private theorem n9854_0_0j1 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t1
private theorem n9854_0_0j2 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t2
private theorem n9854_0_0j3 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t3
private theorem n9854_0_0j5 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t5
private theorem n9854_0_0j6 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9854_0_0v (fun _ => activeSpan136) n9854_0_0t6
private theorem n9854_0_0j7 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t7
private theorem n9854_0_0j8 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t8
private theorem n9854_0_0j9 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9854_0_0v (by simp) n9854_0_0t9
private theorem n9854_0_0j4 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9854_valid endpointValue9855_valid endpointPass9854_4
private theorem n9854_0_0j10 : SpanFeatureComponent (atomOwner ⟨9854,by decide⟩) 136 (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9854_valid endpointValue9855_valid endpointPass9854_10
theorem atomReplay9854 : Numerics.SpanFeatureBounds (atomOwner ⟨9854,by decide⟩) (atomSpan ⟨9854,by decide⟩) (atomLeft ⟨9854,by decide⟩) (atomRight ⟨9854,by decide⟩) := by
  have hs : atomSpan ⟨9854,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9854,by decide⟩ = (⟨1142588813,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9854,by decide⟩ = (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9854_0_0j0
  · exact n9854_0_0j1
  · exact n9854_0_0j2
  · exact n9854_0_0j3
  · exact n9854_0_0j4
  · exact n9854_0_0j5
  · exact n9854_0_0j6
  · exact n9854_0_0j7
  · exact n9854_0_0j8
  · exact n9854_0_0j9
  · exact n9854_0_0j10
private theorem n9855_0_0j0 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t0
private theorem n9855_0_0j1 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t1
private theorem n9855_0_0j2 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t2
private theorem n9855_0_0j3 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t3
private theorem n9855_0_0j5 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t5
private theorem n9855_0_0j6 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9855_0_0v (fun _ => activeSpan136) n9855_0_0t6
private theorem n9855_0_0j7 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t7
private theorem n9855_0_0j8 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t8
private theorem n9855_0_0j9 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9855_0_0v (by simp) n9855_0_0t9
private theorem n9855_0_0j4 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9855_valid endpointValue9856_valid endpointPass9855_4
private theorem n9855_0_0j10 : SpanFeatureComponent (atomOwner ⟨9855,by decide⟩) 136 (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9855_valid endpointValue9856_valid endpointPass9855_10
theorem atomReplay9855 : Numerics.SpanFeatureBounds (atomOwner ⟨9855,by decide⟩) (atomSpan ⟨9855,by decide⟩) (atomLeft ⟨9855,by decide⟩) (atomRight ⟨9855,by decide⟩) := by
  have hs : atomSpan ⟨9855,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9855,by decide⟩ = (⟨3856283119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9855,by decide⟩ = (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9855_0_0j0
  · exact n9855_0_0j1
  · exact n9855_0_0j2
  · exact n9855_0_0j3
  · exact n9855_0_0j4
  · exact n9855_0_0j5
  · exact n9855_0_0j6
  · exact n9855_0_0j7
  · exact n9855_0_0j8
  · exact n9855_0_0j9
  · exact n9855_0_0j10

theorem replayPart307 : CoversIndices AtomReplayed 9824 9856 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9824 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9824
  · intro h
    exact atomReplay9825
  · intro h
    exact atomReplay9826
  · intro h
    exact atomReplay9827
  · intro h
    exact atomReplay9828
  · intro h
    exact atomReplay9829
  · intro h
    exact atomReplay9830
  · intro h
    exact atomReplay9831
  · intro h
    exact atomReplay9832
  · intro h
    exact atomReplay9833
  · intro h
    exact atomReplay9834
  · intro h
    exact atomReplay9835
  · intro h
    exact atomReplay9836
  · intro h
    exact atomReplay9837
  · intro h
    exact atomReplay9838
  · intro h
    exact atomReplay9839
  · intro h
    exact atomReplay9840
  · intro h
    exact atomReplay9841
  · intro h
    exact atomReplay9842
  · intro h
    exact atomReplay9843
  · intro h
    exact atomReplay9844
  · intro h
    exact atomReplay9845
  · intro h
    exact atomReplay9846
  · intro h
    exact atomReplay9847
  · intro h
    exact atomReplay9848
  · intro h
    exact atomReplay9849
  · intro h
    exact atomReplay9850
  · intro h
    exact atomReplay9851
  · intro h
    exact atomReplay9852
  · intro h
    exact atomReplay9853
  · intro h
    exact atomReplay9854
  · intro h
    exact atomReplay9855
end Frankl.CertificateFeature
