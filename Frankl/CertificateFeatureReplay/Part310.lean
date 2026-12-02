import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part310
import Frankl.CertificateFeatureReplay.Part308
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9920_0_0j0 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t0
private theorem n9920_0_0j1 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t1
private theorem n9920_0_0j2 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t2
private theorem n9920_0_0j3 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t3
private theorem n9920_0_0j5 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t5
private theorem n9920_0_0j6 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9920_0_0v (fun _ => activeSpan136) n9920_0_0t6
private theorem n9920_0_0j7 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t7
private theorem n9920_0_0j8 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t8
private theorem n9920_0_0j9 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9920_0_0v (by simp) n9920_0_0t9
private theorem n9920_0_0j4 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9920_valid endpointValue9921_valid endpointPass9920_4
private theorem n9920_0_0j10 : SpanFeatureComponent (atomOwner ⟨9920,by decide⟩) 136 (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) (⟨482442119,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9920_valid endpointValue9921_valid endpointPass9920_10
theorem atomReplay9920 : Numerics.SpanFeatureBounds (atomOwner ⟨9920,by decide⟩) (atomSpan ⟨9920,by decide⟩) (atomLeft ⟨9920,by decide⟩) (atomRight ⟨9920,by decide⟩) := by
  have hs : atomSpan ⟨9920,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9920,by decide⟩ = (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9920,by decide⟩ = (⟨482442119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9920_0_0j0
  · exact n9920_0_0j1
  · exact n9920_0_0j2
  · exact n9920_0_0j3
  · exact n9920_0_0j4
  · exact n9920_0_0j5
  · exact n9920_0_0j6
  · exact n9920_0_0j7
  · exact n9920_0_0j8
  · exact n9920_0_0j9
  · exact n9920_0_0j10
private theorem n9921_0_0j0 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t0
private theorem n9921_0_0j1 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t1
private theorem n9921_0_0j2 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t2
private theorem n9921_0_0j3 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t3
private theorem n9921_0_0j5 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t5
private theorem n9921_0_0j6 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9921_0_0v (fun _ => activeSpan136) n9921_0_0t6
private theorem n9921_0_0j7 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t7
private theorem n9921_0_0j8 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t8
private theorem n9921_0_0j9 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9921_0_0v (by simp) n9921_0_0t9
private theorem n9921_0_0j4 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9921_valid endpointValue9922_valid endpointPass9921_4
private theorem n9921_0_0j10 : SpanFeatureComponent (atomOwner ⟨9921,by decide⟩) 136 (⟨482442119,707788800,by decide,by decide⟩ : ℚ) (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9921_valid endpointValue9922_valid endpointPass9921_10
theorem atomReplay9921 : Numerics.SpanFeatureBounds (atomOwner ⟨9921,by decide⟩) (atomSpan ⟨9921,by decide⟩) (atomLeft ⟨9921,by decide⟩) (atomRight ⟨9921,by decide⟩) := by
  have hs : atomSpan ⟨9921,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9921,by decide⟩ = (⟨482442119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9921,by decide⟩ = (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9921_0_0j0
  · exact n9921_0_0j1
  · exact n9921_0_0j2
  · exact n9921_0_0j3
  · exact n9921_0_0j4
  · exact n9921_0_0j5
  · exact n9921_0_0j6
  · exact n9921_0_0j7
  · exact n9921_0_0j8
  · exact n9921_0_0j9
  · exact n9921_0_0j10
private theorem n9922_0_0j0 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t0
private theorem n9922_0_0j1 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t1
private theorem n9922_0_0j2 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t2
private theorem n9922_0_0j3 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t3
private theorem n9922_0_0j5 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t5
private theorem n9922_0_0j6 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9922_0_0v (fun _ => activeSpan136) n9922_0_0t6
private theorem n9922_0_0j7 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t7
private theorem n9922_0_0j8 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t8
private theorem n9922_0_0j9 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9922_0_0v (by simp) n9922_0_0t9
private theorem n9922_0_0j4 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9922_valid endpointValue9923_valid endpointPass9922_4
private theorem n9922_0_0j10 : SpanFeatureComponent (atomOwner ⟨9922,by decide⟩) 136 (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) (⟨142949679,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9922_valid endpointValue9923_valid endpointPass9922_10
theorem atomReplay9922 : Numerics.SpanFeatureBounds (atomOwner ⟨9922,by decide⟩) (atomSpan ⟨9922,by decide⟩) (atomLeft ⟨9922,by decide⟩) (atomRight ⟨9922,by decide⟩) := by
  have hs : atomSpan ⟨9922,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9922,by decide⟩ = (⟨30876712867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9922,by decide⟩ = (⟨142949679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9922_0_0j0
  · exact n9922_0_0j1
  · exact n9922_0_0j2
  · exact n9922_0_0j3
  · exact n9922_0_0j4
  · exact n9922_0_0j5
  · exact n9922_0_0j6
  · exact n9922_0_0j7
  · exact n9922_0_0j8
  · exact n9922_0_0j9
  · exact n9922_0_0j10
private theorem n9923_0_0j0 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t0
private theorem n9923_0_0j1 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t1
private theorem n9923_0_0j2 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t2
private theorem n9923_0_0j3 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t3
private theorem n9923_0_0j5 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t5
private theorem n9923_0_0j6 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9923_0_0v (fun _ => activeSpan136) n9923_0_0t6
private theorem n9923_0_0j7 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t7
private theorem n9923_0_0j8 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t8
private theorem n9923_0_0j9 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9923_0_0v (by simp) n9923_0_0t9
private theorem n9923_0_0j4 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9923_valid endpointValue9924_valid endpointPass9923_4
private theorem n9923_0_0j10 : SpanFeatureComponent (atomOwner ⟨9923,by decide⟩) 136 (⟨142949679,209715200,by decide,by decide⟩ : ℚ) (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9923_valid endpointValue9924_valid endpointPass9923_10
theorem atomReplay9923 : Numerics.SpanFeatureBounds (atomOwner ⟨9923,by decide⟩) (atomSpan ⟨9923,by decide⟩) (atomLeft ⟨9923,by decide⟩) (atomRight ⟨9923,by decide⟩) := by
  have hs : atomSpan ⟨9923,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9923,by decide⟩ = (⟨142949679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9923,by decide⟩ = (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9923_0_0j0
  · exact n9923_0_0j1
  · exact n9923_0_0j2
  · exact n9923_0_0j3
  · exact n9923_0_0j4
  · exact n9923_0_0j5
  · exact n9923_0_0j6
  · exact n9923_0_0j7
  · exact n9923_0_0j8
  · exact n9923_0_0j9
  · exact n9923_0_0j10
private theorem n9924_0_0j0 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t0
private theorem n9924_0_0j1 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t1
private theorem n9924_0_0j2 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t2
private theorem n9924_0_0j3 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t3
private theorem n9924_0_0j5 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t5
private theorem n9924_0_0j6 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9924_0_0v (fun _ => activeSpan136) n9924_0_0t6
private theorem n9924_0_0j7 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t7
private theorem n9924_0_0j8 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t8
private theorem n9924_0_0j9 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9924_0_0v (by simp) n9924_0_0t9
private theorem n9924_0_0j4 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9924_valid endpointValue9925_valid endpointPass9924_4
private theorem n9924_0_0j10 : SpanFeatureComponent (atomOwner ⟨9924,by decide⟩) 136 (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) (⟨60308531,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9924_valid endpointValue9925_valid endpointPass9924_10
theorem atomReplay9924 : Numerics.SpanFeatureBounds (atomOwner ⟨9924,by decide⟩) (atomSpan ⟨9924,by decide⟩) (atomLeft ⟨9924,by decide⟩) (atomRight ⟨9924,by decide⟩) := by
  have hs : atomSpan ⟨9924,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9924,by decide⟩ = (⟨30877549001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9924,by decide⟩ = (⟨60308531,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9924_0_0j0
  · exact n9924_0_0j1
  · exact n9924_0_0j2
  · exact n9924_0_0j3
  · exact n9924_0_0j4
  · exact n9924_0_0j5
  · exact n9924_0_0j6
  · exact n9924_0_0j7
  · exact n9924_0_0j8
  · exact n9924_0_0j9
  · exact n9924_0_0j10
private theorem n9925_0_0j0 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t0
private theorem n9925_0_0j1 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t1
private theorem n9925_0_0j2 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t2
private theorem n9925_0_0j3 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t3
private theorem n9925_0_0j5 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t5
private theorem n9925_0_0j6 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9925_0_0v (fun _ => activeSpan136) n9925_0_0t6
private theorem n9925_0_0j7 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t7
private theorem n9925_0_0j8 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t8
private theorem n9925_0_0j9 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9925_0_0v (by simp) n9925_0_0t9
private theorem n9925_0_0j4 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9925_valid endpointValue9926_valid endpointPass9925_4
private theorem n9925_0_0j10 : SpanFeatureComponent (atomOwner ⟨9925,by decide⟩) 136 (⟨60308531,88473600,by decide,by decide⟩ : ℚ) (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9925_valid endpointValue9926_valid endpointPass9925_10
theorem atomReplay9925 : Numerics.SpanFeatureBounds (atomOwner ⟨9925,by decide⟩) (atomSpan ⟨9925,by decide⟩) (atomLeft ⟨9925,by decide⟩) (atomRight ⟨9925,by decide⟩) := by
  have hs : atomSpan ⟨9925,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9925,by decide⟩ = (⟨60308531,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9925,by decide⟩ = (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9925_0_0j0
  · exact n9925_0_0j1
  · exact n9925_0_0j2
  · exact n9925_0_0j3
  · exact n9925_0_0j4
  · exact n9925_0_0j5
  · exact n9925_0_0j6
  · exact n9925_0_0j7
  · exact n9925_0_0j8
  · exact n9925_0_0j9
  · exact n9925_0_0j10
private theorem n9926_0_0j0 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t0
private theorem n9926_0_0j1 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t1
private theorem n9926_0_0j2 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t2
private theorem n9926_0_0j3 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t3
private theorem n9926_0_0j5 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t5
private theorem n9926_0_0j6 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9926_0_0v (fun _ => activeSpan136) n9926_0_0t6
private theorem n9926_0_0j7 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t7
private theorem n9926_0_0j8 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t8
private theorem n9926_0_0j9 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9926_0_0v (by simp) n9926_0_0t9
private theorem n9926_0_0j4 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9926_valid endpointValue9927_valid endpointPass9926_4
private theorem n9926_0_0j10 : SpanFeatureComponent (atomOwner ⟨9926,by decide⟩) 136 (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9926_valid endpointValue9927_valid endpointPass9926_10
theorem atomReplay9926 : Numerics.SpanFeatureBounds (atomOwner ⟨9926,by decide⟩) (atomSpan ⟨9926,by decide⟩) (atomLeft ⟨9926,by decide⟩) (atomRight ⟨9926,by decide⟩) := by
  have hs : atomSpan ⟨9926,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9926,by decide⟩ = (⟨1143643973,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9926,by decide⟩ = (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9926_0_0j0
  · exact n9926_0_0j1
  · exact n9926_0_0j2
  · exact n9926_0_0j3
  · exact n9926_0_0j4
  · exact n9926_0_0j5
  · exact n9926_0_0j6
  · exact n9926_0_0j7
  · exact n9926_0_0j8
  · exact n9926_0_0j9
  · exact n9926_0_0j10
private theorem n9927_0_0j0 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t0
private theorem n9927_0_0j1 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t1
private theorem n9927_0_0j2 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t2
private theorem n9927_0_0j3 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t3
private theorem n9927_0_0j5 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t5
private theorem n9927_0_0j6 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9927_0_0v (fun _ => activeSpan136) n9927_0_0t6
private theorem n9927_0_0j7 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t7
private theorem n9927_0_0j8 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t8
private theorem n9927_0_0j9 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9927_0_0v (by simp) n9927_0_0t9
private theorem n9927_0_0j4 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9927_valid endpointValue9928_valid endpointPass9927_4
private theorem n9927_0_0j10 : SpanFeatureComponent (atomOwner ⟨9927,by decide⟩) 136 (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9927_valid endpointValue9928_valid endpointPass9927_10
theorem atomReplay9927 : Numerics.SpanFeatureBounds (atomOwner ⟨9927,by decide⟩) (atomSpan ⟨9927,by decide⟩) (atomLeft ⟨9927,by decide⟩) (atomRight ⟨9927,by decide⟩) := by
  have hs : atomSpan ⟨9927,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9927,by decide⟩ = (⟨3859850899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9927,by decide⟩ = (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9927_0_0j0
  · exact n9927_0_0j1
  · exact n9927_0_0j2
  · exact n9927_0_0j3
  · exact n9927_0_0j4
  · exact n9927_0_0j5
  · exact n9927_0_0j6
  · exact n9927_0_0j7
  · exact n9927_0_0j8
  · exact n9927_0_0j9
  · exact n9927_0_0j10
private theorem n9928_0_0j0 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t0
private theorem n9928_0_0j1 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t1
private theorem n9928_0_0j2 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t2
private theorem n9928_0_0j3 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t3
private theorem n9928_0_0j5 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t5
private theorem n9928_0_0j6 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9928_0_0v (fun _ => activeSpan136) n9928_0_0t6
private theorem n9928_0_0j7 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t7
private theorem n9928_0_0j8 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t8
private theorem n9928_0_0j9 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9928_0_0v (by simp) n9928_0_0t9
private theorem n9928_0_0j4 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9928_valid endpointValue9929_valid endpointPass9928_4
private theorem n9928_0_0j10 : SpanFeatureComponent (atomOwner ⟨9928,by decide⟩) 136 (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) (⟨17870167,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9928_valid endpointValue9929_valid endpointPass9928_10
theorem atomReplay9928 : Numerics.SpanFeatureBounds (atomOwner ⟨9928,by decide⟩) (atomSpan ⟨9928,by decide⟩) (atomLeft ⟨9928,by decide⟩) (atomRight ⟨9928,by decide⟩) := by
  have hs : atomSpan ⟨9928,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9928,by decide⟩ = (⟨30879227629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9928,by decide⟩ = (⟨17870167,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9928_0_0j0
  · exact n9928_0_0j1
  · exact n9928_0_0j2
  · exact n9928_0_0j3
  · exact n9928_0_0j4
  · exact n9928_0_0j5
  · exact n9928_0_0j6
  · exact n9928_0_0j7
  · exact n9928_0_0j8
  · exact n9928_0_0j9
  · exact n9928_0_0j10
private theorem n9929_0_0j0 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t0
private theorem n9929_0_0j1 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t1
private theorem n9929_0_0j2 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t2
private theorem n9929_0_0j3 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t3
private theorem n9929_0_0j5 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t5
private theorem n9929_0_0j6 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9929_0_0v (fun _ => activeSpan136) n9929_0_0t6
private theorem n9929_0_0j7 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t7
private theorem n9929_0_0j8 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t8
private theorem n9929_0_0j9 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9929_0_0v (by simp) n9929_0_0t9
private theorem n9929_0_0j4 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9929_valid endpointValue9930_valid endpointPass9929_4
private theorem n9929_0_0j10 : SpanFeatureComponent (atomOwner ⟨9929,by decide⟩) 136 (⟨17870167,26214400,by decide,by decide⟩ : ℚ) (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9929_valid endpointValue9930_valid endpointPass9929_10
theorem atomReplay9929 : Numerics.SpanFeatureBounds (atomOwner ⟨9929,by decide⟩) (atomSpan ⟨9929,by decide⟩) (atomLeft ⟨9929,by decide⟩) (atomRight ⟨9929,by decide⟩) := by
  have hs : atomSpan ⟨9929,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9929,by decide⟩ = (⟨17870167,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9929,by decide⟩ = (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9929_0_0j0
  · exact n9929_0_0j1
  · exact n9929_0_0j2
  · exact n9929_0_0j3
  · exact n9929_0_0j4
  · exact n9929_0_0j5
  · exact n9929_0_0j6
  · exact n9929_0_0j7
  · exact n9929_0_0j8
  · exact n9929_0_0j9
  · exact n9929_0_0j10
private theorem n9930_0_0j0 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t0
private theorem n9930_0_0j1 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t1
private theorem n9930_0_0j2 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t2
private theorem n9930_0_0j3 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t3
private theorem n9930_0_0j5 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t5
private theorem n9930_0_0j6 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9930_0_0v (fun _ => activeSpan136) n9930_0_0t6
private theorem n9930_0_0j7 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t7
private theorem n9930_0_0j8 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t8
private theorem n9930_0_0j9 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9930_0_0v (by simp) n9930_0_0t9
private theorem n9930_0_0j4 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9930_valid endpointValue9931_valid endpointPass9930_4
private theorem n9930_0_0j10 : SpanFeatureComponent (atomOwner ⟨9930,by decide⟩) 136 (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9930_valid endpointValue9931_valid endpointPass9930_10
theorem atomReplay9930 : Numerics.SpanFeatureBounds (atomOwner ⟨9930,by decide⟩) (atomSpan ⟨9930,by decide⟩) (atomLeft ⟨9930,by decide⟩) (atomRight ⟨9930,by decide⟩) := by
  have hs : atomSpan ⟨9930,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9930,by decide⟩ = (⟨30880070027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9930,by decide⟩ = (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9930_0_0j0
  · exact n9930_0_0j1
  · exact n9930_0_0j2
  · exact n9930_0_0j3
  · exact n9930_0_0j4
  · exact n9930_0_0j5
  · exact n9930_0_0j6
  · exact n9930_0_0j7
  · exact n9930_0_0j8
  · exact n9930_0_0j9
  · exact n9930_0_0j10
private theorem n9931_0_0j0 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t0
private theorem n9931_0_0j1 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t1
private theorem n9931_0_0j2 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t2
private theorem n9931_0_0j3 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t3
private theorem n9931_0_0j5 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t5
private theorem n9931_0_0j6 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9931_0_0v (fun _ => activeSpan136) n9931_0_0t6
private theorem n9931_0_0j7 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t7
private theorem n9931_0_0j8 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t8
private theorem n9931_0_0j9 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9931_0_0v (by simp) n9931_0_0t9
private theorem n9931_0_0j4 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9931_valid endpointValue9932_valid endpointPass9931_4
private theorem n9931_0_0j10 : SpanFeatureComponent (atomOwner ⟨9931,by decide⟩) 136 (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9931_valid endpointValue9932_valid endpointPass9931_10
theorem atomReplay9931 : Numerics.SpanFeatureBounds (atomOwner ⟨9931,by decide⟩) (atomSpan ⟨9931,by decide⟩) (atomLeft ⟨9931,by decide⟩) (atomRight ⟨9931,by decide⟩) := by
  have hs : atomSpan ⟨9931,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9931,by decide⟩ = (⟨3860061497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9931,by decide⟩ = (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9931_0_0j0
  · exact n9931_0_0j1
  · exact n9931_0_0j2
  · exact n9931_0_0j3
  · exact n9931_0_0j4
  · exact n9931_0_0j5
  · exact n9931_0_0j6
  · exact n9931_0_0j7
  · exact n9931_0_0j8
  · exact n9931_0_0j9
  · exact n9931_0_0j10
private theorem n9932_0_0j0 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t0
private theorem n9932_0_0j1 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t1
private theorem n9932_0_0j2 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t2
private theorem n9932_0_0j3 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t3
private theorem n9932_0_0j5 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t5
private theorem n9932_0_0j6 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9932_0_0v (fun _ => activeSpan136) n9932_0_0t6
private theorem n9932_0_0j7 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t7
private theorem n9932_0_0j8 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t8
private theorem n9932_0_0j9 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9932_0_0v (by simp) n9932_0_0t9
private theorem n9932_0_0j4 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9932_valid endpointValue9933_valid endpointPass9932_4
private theorem n9932_0_0j10 : SpanFeatureComponent (atomOwner ⟨9932,by decide⟩) 136 (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) (⟨7539389,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9932_valid endpointValue9933_valid endpointPass9932_10
theorem atomReplay9932 : Numerics.SpanFeatureBounds (atomOwner ⟨9932,by decide⟩) (atomSpan ⟨9932,by decide⟩) (atomLeft ⟨9932,by decide⟩) (atomRight ⟨9932,by decide⟩) := by
  have hs : atomSpan ⟨9932,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9932,by decide⟩ = (⟨1143737571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9932,by decide⟩ = (⟨7539389,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9932_0_0j0
  · exact n9932_0_0j1
  · exact n9932_0_0j2
  · exact n9932_0_0j3
  · exact n9932_0_0j4
  · exact n9932_0_0j5
  · exact n9932_0_0j6
  · exact n9932_0_0j7
  · exact n9932_0_0j8
  · exact n9932_0_0j9
  · exact n9932_0_0j10
private theorem n9933_0_0j0 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t0
private theorem n9933_0_0j1 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t1
private theorem n9933_0_0j2 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t2
private theorem n9933_0_0j3 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t3
private theorem n9933_0_0j5 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t5
private theorem n9933_0_0j6 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9933_0_0v (fun _ => activeSpan136) n9933_0_0t6
private theorem n9933_0_0j7 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t7
private theorem n9933_0_0j8 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t8
private theorem n9933_0_0j9 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9933_0_0v (by simp) n9933_0_0t9
private theorem n9933_0_0j4 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9933_valid endpointValue9934_valid endpointPass9933_4
private theorem n9933_0_0j10 : SpanFeatureComponent (atomOwner ⟨9933,by decide⟩) 136 (⟨7539389,11059200,by decide,by decide⟩ : ℚ) (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9933_valid endpointValue9934_valid endpointPass9933_10
theorem atomReplay9933 : Numerics.SpanFeatureBounds (atomOwner ⟨9933,by decide⟩) (atomSpan ⟨9933,by decide⟩) (atomLeft ⟨9933,by decide⟩) (atomRight ⟨9933,by decide⟩) := by
  have hs : atomSpan ⟨9933,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9933,by decide⟩ = (⟨7539389,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9933,by decide⟩ = (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9933_0_0j0
  · exact n9933_0_0j1
  · exact n9933_0_0j2
  · exact n9933_0_0j3
  · exact n9933_0_0j4
  · exact n9933_0_0j5
  · exact n9933_0_0j6
  · exact n9933_0_0j7
  · exact n9933_0_0j8
  · exact n9933_0_0j9
  · exact n9933_0_0j10
private theorem n9934_0_0j0 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t0
private theorem n9934_0_0j1 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t1
private theorem n9934_0_0j2 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t2
private theorem n9934_0_0j3 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t3
private theorem n9934_0_0j5 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t5
private theorem n9934_0_0j6 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9934_0_0v (fun _ => activeSpan136) n9934_0_0t6
private theorem n9934_0_0j7 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t7
private theorem n9934_0_0j8 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t8
private theorem n9934_0_0j9 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9934_0_0v (by simp) n9934_0_0t9
private theorem n9934_0_0j4 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9934_valid endpointValue9935_valid endpointPass9934_4
private theorem n9934_0_0j10 : SpanFeatureComponent (atomOwner ⟨9934,by decide⟩) 136 (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) (⟨142973077,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9934_valid endpointValue9935_valid endpointPass9934_10
theorem atomReplay9934 : Numerics.SpanFeatureBounds (atomOwner ⟨9934,by decide⟩) (atomSpan ⟨9934,by decide⟩) (atomLeft ⟨9934,by decide⟩) (atomRight ⟨9934,by decide⟩) := by
  have hs : atomSpan ⟨9934,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9934,by decide⟩ = (⟨30881760751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9934,by decide⟩ = (⟨142973077,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9934_0_0j0
  · exact n9934_0_0j1
  · exact n9934_0_0j2
  · exact n9934_0_0j3
  · exact n9934_0_0j4
  · exact n9934_0_0j5
  · exact n9934_0_0j6
  · exact n9934_0_0j7
  · exact n9934_0_0j8
  · exact n9934_0_0j9
  · exact n9934_0_0j10
private theorem n9935_0_0j0 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t0
private theorem n9935_0_0j1 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t1
private theorem n9935_0_0j2 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t2
private theorem n9935_0_0j3 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t3
private theorem n9935_0_0j5 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t5
private theorem n9935_0_0j6 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9935_0_0v (fun _ => activeSpan136) n9935_0_0t6
private theorem n9935_0_0j7 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t7
private theorem n9935_0_0j8 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t8
private theorem n9935_0_0j9 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9935_0_0v (by simp) n9935_0_0t9
private theorem n9935_0_0j4 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9935_valid endpointValue9936_valid endpointPass9935_4
private theorem n9935_0_0j10 : SpanFeatureComponent (atomOwner ⟨9935,by decide⟩) 136 (⟨142973077,209715200,by decide,by decide⟩ : ℚ) (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9935_valid endpointValue9936_valid endpointPass9935_10
theorem atomReplay9935 : Numerics.SpanFeatureBounds (atomOwner ⟨9935,by decide⟩) (atomSpan ⟨9935,by decide⟩) (atomLeft ⟨9935,by decide⟩) (atomRight ⟨9935,by decide⟩) := by
  have hs : atomSpan ⟨9935,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9935,by decide⟩ = (⟨142973077,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9935,by decide⟩ = (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9935_0_0j0
  · exact n9935_0_0j1
  · exact n9935_0_0j2
  · exact n9935_0_0j3
  · exact n9935_0_0j4
  · exact n9935_0_0j5
  · exact n9935_0_0j6
  · exact n9935_0_0j7
  · exact n9935_0_0j8
  · exact n9935_0_0j9
  · exact n9935_0_0j10
private theorem n9936_0_0j0 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t0
private theorem n9936_0_0j1 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t1
private theorem n9936_0_0j2 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t2
private theorem n9936_0_0j3 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t3
private theorem n9936_0_0j5 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t5
private theorem n9936_0_0j6 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9936_0_0v (fun _ => activeSpan136) n9936_0_0t6
private theorem n9936_0_0j7 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t7
private theorem n9936_0_0j8 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t8
private theorem n9936_0_0j9 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9936_0_0v (by simp) n9936_0_0t9
private theorem n9936_0_0j4 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9936_valid endpointValue9937_valid endpointPass9936_4
private theorem n9936_0_0j10 : SpanFeatureComponent (atomOwner ⟨9936,by decide⟩) 136 (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) (⟨482547403,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9936_valid endpointValue9937_valid endpointPass9936_10
theorem atomReplay9936 : Numerics.SpanFeatureBounds (atomOwner ⟨9936,by decide⟩) (atomSpan ⟨9936,by decide⟩) (atomLeft ⟨9936,by decide⟩) (atomRight ⟨9936,by decide⟩) := by
  have hs : atomSpan ⟨9936,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9936,by decide⟩ = (⟨30882608981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9936,by decide⟩ = (⟨482547403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9936_0_0j0
  · exact n9936_0_0j1
  · exact n9936_0_0j2
  · exact n9936_0_0j3
  · exact n9936_0_0j4
  · exact n9936_0_0j5
  · exact n9936_0_0j6
  · exact n9936_0_0j7
  · exact n9936_0_0j8
  · exact n9936_0_0j9
  · exact n9936_0_0j10
private theorem n9937_0_0j0 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t0
private theorem n9937_0_0j1 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t1
private theorem n9937_0_0j2 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t2
private theorem n9937_0_0j3 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t3
private theorem n9937_0_0j5 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t5
private theorem n9937_0_0j6 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9937_0_0v (fun _ => activeSpan136) n9937_0_0t6
private theorem n9937_0_0j7 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t7
private theorem n9937_0_0j8 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t8
private theorem n9937_0_0j9 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9937_0_0v (by simp) n9937_0_0t9
private theorem n9937_0_0j4 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9937_valid endpointValue9938_valid endpointPass9937_4
private theorem n9937_0_0j10 : SpanFeatureComponent (atomOwner ⟨9937,by decide⟩) 136 (⟨482547403,707788800,by decide,by decide⟩ : ℚ) (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9937_valid endpointValue9938_valid endpointPass9937_10
theorem atomReplay9937 : Numerics.SpanFeatureBounds (atomOwner ⟨9937,by decide⟩) (atomSpan ⟨9937,by decide⟩) (atomLeft ⟨9937,by decide⟩) (atomRight ⟨9937,by decide⟩) := by
  have hs : atomSpan ⟨9937,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9937,by decide⟩ = (⟨482547403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9937,by decide⟩ = (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9937_0_0j0
  · exact n9937_0_0j1
  · exact n9937_0_0j2
  · exact n9937_0_0j3
  · exact n9937_0_0j4
  · exact n9937_0_0j5
  · exact n9937_0_0j6
  · exact n9937_0_0j7
  · exact n9937_0_0j8
  · exact n9937_0_0j9
  · exact n9937_0_0j10
private theorem n9938_0_0j0 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t0
private theorem n9938_0_0j1 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t1
private theorem n9938_0_0j2 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t2
private theorem n9938_0_0j3 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t3
private theorem n9938_0_0j5 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t5
private theorem n9938_0_0j6 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9938_0_0v (fun _ => activeSpan136) n9938_0_0t6
private theorem n9938_0_0j7 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t7
private theorem n9938_0_0j8 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t8
private theorem n9938_0_0j9 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9938_0_0v (by simp) n9938_0_0t9
private theorem n9938_0_0j4 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9938_valid endpointValue9939_valid endpointPass9938_4
private theorem n9938_0_0j10 : SpanFeatureComponent (atomOwner ⟨9938,by decide⟩) 136 (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9938_valid endpointValue9939_valid endpointPass9938_10
theorem atomReplay9938 : Numerics.SpanFeatureBounds (atomOwner ⟨9938,by decide⟩) (atomSpan ⟨9938,by decide⟩) (atomLeft ⟨9938,by decide⟩) (atomRight ⟨9938,by decide⟩) := by
  have hs : atomSpan ⟨9938,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9938,by decide⟩ = (⟨1143831817,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9938,by decide⟩ = (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9938_0_0j0
  · exact n9938_0_0j1
  · exact n9938_0_0j2
  · exact n9938_0_0j3
  · exact n9938_0_0j4
  · exact n9938_0_0j5
  · exact n9938_0_0j6
  · exact n9938_0_0j7
  · exact n9938_0_0j8
  · exact n9938_0_0j9
  · exact n9938_0_0j10
private theorem n9939_0_0j0 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t0
private theorem n9939_0_0j1 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t1
private theorem n9939_0_0j2 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t2
private theorem n9939_0_0j3 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t3
private theorem n9939_0_0j5 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t5
private theorem n9939_0_0j6 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9939_0_0v (fun _ => activeSpan136) n9939_0_0t6
private theorem n9939_0_0j7 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t7
private theorem n9939_0_0j8 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t8
private theorem n9939_0_0j9 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9939_0_0v (by simp) n9939_0_0t9
private theorem n9939_0_0j4 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9939_valid endpointValue9940_valid endpointPass9939_4
private theorem n9939_0_0j10 : SpanFeatureComponent (atomOwner ⟨9939,by decide⟩) 136 (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9939_valid endpointValue9940_valid endpointPass9939_10
theorem atomReplay9939 : Numerics.SpanFeatureBounds (atomOwner ⟨9939,by decide⟩) (atomSpan ⟨9939,by decide⟩) (atomLeft ⟨9939,by decide⟩) (atomRight ⟨9939,by decide⟩) := by
  have hs : atomSpan ⟨9939,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9939,by decide⟩ = (⟨3860485597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9939,by decide⟩ = (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9939_0_0j0
  · exact n9939_0_0j1
  · exact n9939_0_0j2
  · exact n9939_0_0j3
  · exact n9939_0_0j4
  · exact n9939_0_0j5
  · exact n9939_0_0j6
  · exact n9939_0_0j7
  · exact n9939_0_0j8
  · exact n9939_0_0j9
  · exact n9939_0_0j10
private theorem n9940_0_0j0 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t0
private theorem n9940_0_0j1 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t1
private theorem n9940_0_0j2 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t2
private theorem n9940_0_0j3 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t3
private theorem n9940_0_0j5 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t5
private theorem n9940_0_0j6 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9940_0_0v (fun _ => activeSpan136) n9940_0_0t6
private theorem n9940_0_0j7 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t7
private theorem n9940_0_0j8 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t8
private theorem n9940_0_0j9 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9940_0_0v (by simp) n9940_0_0t9
private theorem n9940_0_0j4 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9940_valid endpointValue9941_valid endpointPass9940_4
private theorem n9940_0_0j10 : SpanFeatureComponent (atomOwner ⟨9940,by decide⟩) 136 (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) (⟨2234139,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9940_valid endpointValue9941_valid endpointPass9940_10
theorem atomReplay9940 : Numerics.SpanFeatureBounds (atomOwner ⟨9940,by decide⟩) (atomSpan ⟨9940,by decide⟩) (atomLeft ⟨9940,by decide⟩) (atomRight ⟨9940,by decide⟩) := by
  have hs : atomSpan ⟨9940,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9940,by decide⟩ = (⟨30884310937,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9940,by decide⟩ = (⟨2234139,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9940_0_0j0
  · exact n9940_0_0j1
  · exact n9940_0_0j2
  · exact n9940_0_0j3
  · exact n9940_0_0j4
  · exact n9940_0_0j5
  · exact n9940_0_0j6
  · exact n9940_0_0j7
  · exact n9940_0_0j8
  · exact n9940_0_0j9
  · exact n9940_0_0j10
private theorem n9941_0_0j0 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t0
private theorem n9941_0_0j1 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t1
private theorem n9941_0_0j2 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t2
private theorem n9941_0_0j3 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t3
private theorem n9941_0_0j5 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t5
private theorem n9941_0_0j6 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9941_0_0v (fun _ => activeSpan136) n9941_0_0t6
private theorem n9941_0_0j7 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t7
private theorem n9941_0_0j8 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t8
private theorem n9941_0_0j9 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9941_0_0v (by simp) n9941_0_0t9
private theorem n9941_0_0j4 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9941_valid endpointValue9942_valid endpointPass9941_4
private theorem n9941_0_0j10 : SpanFeatureComponent (atomOwner ⟨9941,by decide⟩) 136 (⟨2234139,3276800,by decide,by decide⟩ : ℚ) (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9941_valid endpointValue9942_valid endpointPass9941_10
theorem atomReplay9941 : Numerics.SpanFeatureBounds (atomOwner ⟨9941,by decide⟩) (atomSpan ⟨9941,by decide⟩) (atomLeft ⟨9941,by decide⟩) (atomRight ⟨9941,by decide⟩) := by
  have hs : atomSpan ⟨9941,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9941,by decide⟩ = (⟨2234139,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9941,by decide⟩ = (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9941_0_0j0
  · exact n9941_0_0j1
  · exact n9941_0_0j2
  · exact n9941_0_0j3
  · exact n9941_0_0j4
  · exact n9941_0_0j5
  · exact n9941_0_0j6
  · exact n9941_0_0j7
  · exact n9941_0_0j8
  · exact n9941_0_0j9
  · exact n9941_0_0j10
private theorem n9942_0_0j0 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t0
private theorem n9942_0_0j1 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t1
private theorem n9942_0_0j2 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t2
private theorem n9942_0_0j3 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t3
private theorem n9942_0_0j5 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t5
private theorem n9942_0_0j6 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9942_0_0v (fun _ => activeSpan136) n9942_0_0t6
private theorem n9942_0_0j7 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t7
private theorem n9942_0_0j8 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t8
private theorem n9942_0_0j9 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9942_0_0v (by simp) n9942_0_0t9
private theorem n9942_0_0j4 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9942_valid endpointValue9943_valid endpointPass9942_4
private theorem n9942_0_0j10 : SpanFeatureComponent (atomOwner ⟨9942,by decide⟩) 136 (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9942_valid endpointValue9943_valid endpointPass9942_10
theorem atomReplay9942 : Numerics.SpanFeatureBounds (atomOwner ⟨9942,by decide⟩) (atomSpan ⟨9942,by decide⟩) (atomLeft ⟨9942,by decide⟩) (atomRight ⟨9942,by decide⟩) := by
  have hs : atomSpan ⟨9942,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9942,by decide⟩ = (⟨30885164567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9942,by decide⟩ = (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9942_0_0j0
  · exact n9942_0_0j1
  · exact n9942_0_0j2
  · exact n9942_0_0j3
  · exact n9942_0_0j4
  · exact n9942_0_0j5
  · exact n9942_0_0j6
  · exact n9942_0_0j7
  · exact n9942_0_0j8
  · exact n9942_0_0j9
  · exact n9942_0_0j10
private theorem n9943_0_0j0 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t0
private theorem n9943_0_0j1 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t1
private theorem n9943_0_0j2 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t2
private theorem n9943_0_0j3 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t3
private theorem n9943_0_0j5 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t5
private theorem n9943_0_0j6 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9943_0_0v (fun _ => activeSpan136) n9943_0_0t6
private theorem n9943_0_0j7 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t7
private theorem n9943_0_0j8 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t8
private theorem n9943_0_0j9 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9943_0_0v (by simp) n9943_0_0t9
private theorem n9943_0_0j4 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9943_valid endpointValue9944_valid endpointPass9943_4
private theorem n9943_0_0j10 : SpanFeatureComponent (atomOwner ⟨9943,by decide⟩) 136 (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9943_valid endpointValue9944_valid endpointPass9943_10
theorem atomReplay9943 : Numerics.SpanFeatureBounds (atomOwner ⟨9943,by decide⟩) (atomSpan ⟨9943,by decide⟩) (atomLeft ⟨9943,by decide⟩) (atomRight ⟨9943,by decide⟩) := by
  have hs : atomSpan ⟨9943,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9943,by decide⟩ = (⟨3860699003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9943,by decide⟩ = (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9943_0_0j0
  · exact n9943_0_0j1
  · exact n9943_0_0j2
  · exact n9943_0_0j3
  · exact n9943_0_0j4
  · exact n9943_0_0j5
  · exact n9943_0_0j6
  · exact n9943_0_0j7
  · exact n9943_0_0j8
  · exact n9943_0_0j9
  · exact n9943_0_0j10
private theorem n9944_0_0j0 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t0
private theorem n9944_0_0j1 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t1
private theorem n9944_0_0j2 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t2
private theorem n9944_0_0j3 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t3
private theorem n9944_0_0j5 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t5
private theorem n9944_0_0j6 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9944_0_0v (fun _ => activeSpan136) n9944_0_0t6
private theorem n9944_0_0j7 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t7
private theorem n9944_0_0j8 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t8
private theorem n9944_0_0j9 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9944_0_0v (by simp) n9944_0_0t9
private theorem n9944_0_0j4 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9944_valid endpointValue9945_valid endpointPass9944_4
private theorem n9944_0_0j10 : SpanFeatureComponent (atomOwner ⟨9944,by decide⟩) 136 (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) (⟨482600753,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9944_valid endpointValue9945_valid endpointPass9944_10
theorem atomReplay9944 : Numerics.SpanFeatureBounds (atomOwner ⟨9944,by decide⟩) (atomSpan ⟨9944,by decide⟩) (atomLeft ⟨9944,by decide⟩) (atomRight ⟨9944,by decide⟩) := by
  have hs : atomSpan ⟨9944,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9944,by decide⟩ = (⟨1143926663,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9944,by decide⟩ = (⟨482600753,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9944_0_0j0
  · exact n9944_0_0j1
  · exact n9944_0_0j2
  · exact n9944_0_0j3
  · exact n9944_0_0j4
  · exact n9944_0_0j5
  · exact n9944_0_0j6
  · exact n9944_0_0j7
  · exact n9944_0_0j8
  · exact n9944_0_0j9
  · exact n9944_0_0j10
private theorem n9945_0_0j0 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t0
private theorem n9945_0_0j1 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t1
private theorem n9945_0_0j2 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t2
private theorem n9945_0_0j3 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t3
private theorem n9945_0_0j5 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t5
private theorem n9945_0_0j6 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9945_0_0v (fun _ => activeSpan136) n9945_0_0t6
private theorem n9945_0_0j7 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t7
private theorem n9945_0_0j8 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t8
private theorem n9945_0_0j9 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9945_0_0v (by simp) n9945_0_0t9
private theorem n9945_0_0j4 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9945_valid endpointValue9946_valid endpointPass9945_4
private theorem n9945_0_0j10 : SpanFeatureComponent (atomOwner ⟨9945,by decide⟩) 136 (⟨482600753,707788800,by decide,by decide⟩ : ℚ) (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9945_valid endpointValue9946_valid endpointPass9945_10
theorem atomReplay9945 : Numerics.SpanFeatureBounds (atomOwner ⟨9945,by decide⟩) (atomSpan ⟨9945,by decide⟩) (atomLeft ⟨9945,by decide⟩) (atomRight ⟨9945,by decide⟩) := by
  have hs : atomSpan ⟨9945,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9945,by decide⟩ = (⟨482600753,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9945,by decide⟩ = (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9945_0_0j0
  · exact n9945_0_0j1
  · exact n9945_0_0j2
  · exact n9945_0_0j3
  · exact n9945_0_0j4
  · exact n9945_0_0j5
  · exact n9945_0_0j6
  · exact n9945_0_0j7
  · exact n9945_0_0j8
  · exact n9945_0_0j9
  · exact n9945_0_0j10
private theorem n9946_0_0j0 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t0
private theorem n9946_0_0j1 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t1
private theorem n9946_0_0j2 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t2
private theorem n9946_0_0j3 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t3
private theorem n9946_0_0j5 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t5
private theorem n9946_0_0j6 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9946_0_0v (fun _ => activeSpan136) n9946_0_0t6
private theorem n9946_0_0j7 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t7
private theorem n9946_0_0j8 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t8
private theorem n9946_0_0j9 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9946_0_0v (by simp) n9946_0_0t9
private theorem n9946_0_0j4 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9946_valid endpointValue9947_valid endpointPass9946_4
private theorem n9946_0_0j10 : SpanFeatureComponent (atomOwner ⟨9946,by decide⟩) 136 (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) (⟨142996787,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9946_valid endpointValue9947_valid endpointPass9946_10
theorem atomReplay9946 : Numerics.SpanFeatureBounds (atomOwner ⟨9946,by decide⟩) (atomSpan ⟨9946,by decide⟩) (atomLeft ⟨9946,by decide⟩) (atomRight ⟨9946,by decide⟩) := by
  have hs : atomSpan ⟨9946,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9946,by decide⟩ = (⟨30886876891,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9946,by decide⟩ = (⟨142996787,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9946_0_0j0
  · exact n9946_0_0j1
  · exact n9946_0_0j2
  · exact n9946_0_0j3
  · exact n9946_0_0j4
  · exact n9946_0_0j5
  · exact n9946_0_0j6
  · exact n9946_0_0j7
  · exact n9946_0_0j8
  · exact n9946_0_0j9
  · exact n9946_0_0j10
private theorem n9947_0_0j0 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t0
private theorem n9947_0_0j1 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t1
private theorem n9947_0_0j2 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t2
private theorem n9947_0_0j3 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t3
private theorem n9947_0_0j5 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t5
private theorem n9947_0_0j6 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9947_0_0v (fun _ => activeSpan136) n9947_0_0t6
private theorem n9947_0_0j7 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t7
private theorem n9947_0_0j8 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t8
private theorem n9947_0_0j9 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9947_0_0v (by simp) n9947_0_0t9
private theorem n9947_0_0j4 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9947_valid endpointValue9948_valid endpointPass9947_4
private theorem n9947_0_0j10 : SpanFeatureComponent (atomOwner ⟨9947,by decide⟩) 136 (⟨142996787,209715200,by decide,by decide⟩ : ℚ) (⟨117829,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9947_valid endpointValue9948_valid endpointPass9947_10
theorem atomReplay9947 : Numerics.SpanFeatureBounds (atomOwner ⟨9947,by decide⟩) (atomSpan ⟨9947,by decide⟩) (atomLeft ⟨9947,by decide⟩) (atomRight ⟨9947,by decide⟩) := by
  have hs : atomSpan ⟨9947,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9947,by decide⟩ = (⟨142996787,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9947,by decide⟩ = (⟨117829,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9947_0_0j0
  · exact n9947_0_0j1
  · exact n9947_0_0j2
  · exact n9947_0_0j3
  · exact n9947_0_0j4
  · exact n9947_0_0j5
  · exact n9947_0_0j6
  · exact n9947_0_0j7
  · exact n9947_0_0j8
  · exact n9947_0_0j9
  · exact n9947_0_0j10
private theorem n9948_0_0j0 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t0
private theorem n9948_0_0j1 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t1
private theorem n9948_0_0j2 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t2
private theorem n9948_0_0j3 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t3
private theorem n9948_0_0j5 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t5
private theorem n9948_0_0j6 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9948_0_0v (fun _ => activeSpan136) n9948_0_0t6
private theorem n9948_0_0j7 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t7
private theorem n9948_0_0j8 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t8
private theorem n9948_0_0j9 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9948_0_0v (by simp) n9948_0_0t9
private theorem n9948_0_0j4 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9948_valid endpointValue9949_valid endpointPass9948_4
private theorem n9948_0_0j10 : SpanFeatureComponent (atomOwner ⟨9948,by decide⟩) 136 (⟨117829,172800,by decide,by decide⟩ : ℚ) (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9948_valid endpointValue9949_valid endpointPass9948_10
theorem atomReplay9948 : Numerics.SpanFeatureBounds (atomOwner ⟨9948,by decide⟩) (atomSpan ⟨9948,by decide⟩) (atomLeft ⟨9948,by decide⟩) (atomRight ⟨9948,by decide⟩) := by
  have hs : atomSpan ⟨9948,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9948,by decide⟩ = (⟨117829,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9948,by decide⟩ = (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9948_0_0j0
  · exact n9948_0_0j1
  · exact n9948_0_0j2
  · exact n9948_0_0j3
  · exact n9948_0_0j4
  · exact n9948_0_0j5
  · exact n9948_0_0j6
  · exact n9948_0_0j7
  · exact n9948_0_0j8
  · exact n9948_0_0j9
  · exact n9948_0_0j10
private theorem n9949_0_0j0 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t0
private theorem n9949_0_0j1 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t1
private theorem n9949_0_0j2 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t2
private theorem n9949_0_0j3 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t3
private theorem n9949_0_0j5 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t5
private theorem n9949_0_0j6 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9949_0_0v (fun _ => activeSpan136) n9949_0_0t6
private theorem n9949_0_0j7 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t7
private theorem n9949_0_0j8 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t8
private theorem n9949_0_0j9 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9949_0_0v (by simp) n9949_0_0t9
private theorem n9949_0_0j4 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9949_valid endpointValue9950_valid endpointPass9949_4
private theorem n9949_0_0j10 : SpanFeatureComponent (atomOwner ⟨9949,by decide⟩) 136 (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) (⟨17876093,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9949_valid endpointValue9950_valid endpointPass9949_10
theorem atomReplay9949 : Numerics.SpanFeatureBounds (atomOwner ⟨9949,by decide⟩) (atomSpan ⟨9949,by decide⟩) (atomLeft ⟨9949,by decide⟩) (atomRight ⟨9949,by decide⟩) := by
  have hs : atomSpan ⟨9949,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9949,by decide⟩ = (⟨3861128287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9949,by decide⟩ = (⟨17876093,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9949_0_0j0
  · exact n9949_0_0j1
  · exact n9949_0_0j2
  · exact n9949_0_0j3
  · exact n9949_0_0j4
  · exact n9949_0_0j5
  · exact n9949_0_0j6
  · exact n9949_0_0j7
  · exact n9949_0_0j8
  · exact n9949_0_0j9
  · exact n9949_0_0j10
private theorem n9950_0_0j0 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t0
private theorem n9950_0_0j1 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t1
private theorem n9950_0_0j2 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t2
private theorem n9950_0_0j3 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t3
private theorem n9950_0_0j5 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t5
private theorem n9950_0_0j6 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9950_0_0v (fun _ => activeSpan136) n9950_0_0t6
private theorem n9950_0_0j7 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t7
private theorem n9950_0_0j8 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t8
private theorem n9950_0_0j9 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9950_0_0v (by simp) n9950_0_0t9
private theorem n9950_0_0j4 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9950_valid endpointValue9951_valid endpointPass9950_4
private theorem n9950_0_0j10 : SpanFeatureComponent (atomOwner ⟨9950,by decide⟩) 136 (⟨17876093,26214400,by decide,by decide⟩ : ℚ) (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9950_valid endpointValue9951_valid endpointPass9950_10
theorem atomReplay9950 : Numerics.SpanFeatureBounds (atomOwner ⟨9950,by decide⟩) (atomSpan ⟨9950,by decide⟩) (atomLeft ⟨9950,by decide⟩) (atomRight ⟨9950,by decide⟩) := by
  have hs : atomSpan ⟨9950,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9950,by decide⟩ = (⟨17876093,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9950,by decide⟩ = (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9950_0_0j0
  · exact n9950_0_0j1
  · exact n9950_0_0j2
  · exact n9950_0_0j3
  · exact n9950_0_0j4
  · exact n9950_0_0j5
  · exact n9950_0_0j6
  · exact n9950_0_0j7
  · exact n9950_0_0j8
  · exact n9950_0_0j9
  · exact n9950_0_0j10
private theorem n9951_0_0j0 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t0
private theorem n9951_0_0j1 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t1
private theorem n9951_0_0j2 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t2
private theorem n9951_0_0j3 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t3
private theorem n9951_0_0j5 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t5
private theorem n9951_0_0j6 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9951_0_0v (fun _ => activeSpan136) n9951_0_0t6
private theorem n9951_0_0j7 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t7
private theorem n9951_0_0j8 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t8
private theorem n9951_0_0j9 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9951_0_0v (by simp) n9951_0_0t9
private theorem n9951_0_0j4 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9951_valid endpointValue9952_valid endpointPass9951_4
private theorem n9951_0_0j10 : SpanFeatureComponent (atomOwner ⟨9951,by decide⟩) 136 (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) (⟨60335191,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9951_valid endpointValue9952_valid endpointPass9951_10
theorem atomReplay9951 : Numerics.SpanFeatureBounds (atomOwner ⟨9951,by decide⟩) (atomSpan ⟨9951,by decide⟩) (atomLeft ⟨9951,by decide⟩) (atomRight ⟨9951,by decide⟩) := by
  have hs : atomSpan ⟨9951,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9951,by decide⟩ = (⟨3861344069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9951,by decide⟩ = (⟨60335191,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9951_0_0j0
  · exact n9951_0_0j1
  · exact n9951_0_0j2
  · exact n9951_0_0j3
  · exact n9951_0_0j4
  · exact n9951_0_0j5
  · exact n9951_0_0j6
  · exact n9951_0_0j7
  · exact n9951_0_0j8
  · exact n9951_0_0j9
  · exact n9951_0_0j10

theorem replayPart310 : CoversIndices AtomReplayed 9920 9952 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9920 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9920
  · intro h
    exact atomReplay9921
  · intro h
    exact atomReplay9922
  · intro h
    exact atomReplay9923
  · intro h
    exact atomReplay9924
  · intro h
    exact atomReplay9925
  · intro h
    exact atomReplay9926
  · intro h
    exact atomReplay9927
  · intro h
    exact atomReplay9928
  · intro h
    exact atomReplay9929
  · intro h
    exact atomReplay9930
  · intro h
    exact atomReplay9931
  · intro h
    exact atomReplay9932
  · intro h
    exact atomReplay9933
  · intro h
    exact atomReplay9934
  · intro h
    exact atomReplay9935
  · intro h
    exact atomReplay9936
  · intro h
    exact atomReplay9937
  · intro h
    exact atomReplay9938
  · intro h
    exact atomReplay9939
  · intro h
    exact atomReplay9940
  · intro h
    exact atomReplay9941
  · intro h
    exact atomReplay9942
  · intro h
    exact atomReplay9943
  · intro h
    exact atomReplay9944
  · intro h
    exact atomReplay9945
  · intro h
    exact atomReplay9946
  · intro h
    exact atomReplay9947
  · intro h
    exact atomReplay9948
  · intro h
    exact atomReplay9949
  · intro h
    exact atomReplay9950
  · intro h
    exact atomReplay9951
end Frankl.CertificateFeature
