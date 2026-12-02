import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part284
import Frankl.CertificateFeatureReplay.Part282
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9088_0_0j0 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t0
private theorem n9088_0_0j1 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t1
private theorem n9088_0_0j2 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t2
private theorem n9088_0_0j3 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t3
private theorem n9088_0_0j5 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t5
private theorem n9088_0_0j6 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9088_0_0v (fun _ => activeSpan134) n9088_0_0t6
private theorem n9088_0_0j7 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t7
private theorem n9088_0_0j8 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t8
private theorem n9088_0_0j9 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9088_0_0v (by simp) n9088_0_0t9
private theorem n9088_0_0j4 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9088_valid endpointValue9089_valid endpointPass9088_4
private theorem n9088_0_0j10 : SpanFeatureComponent (atomOwner ⟨9088,by decide⟩) 134 (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) (⟨477225071,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9088_valid endpointValue9089_valid endpointPass9088_10
theorem atomReplay9088 : Numerics.SpanFeatureBounds (atomOwner ⟨9088,by decide⟩) (atomSpan ⟨9088,by decide⟩) (atomLeft ⟨9088,by decide⟩) (atomRight ⟨9088,by decide⟩) := by
  have hs : atomSpan ⟨9088,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9088,by decide⟩ = (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9088,by decide⟩ = (⟨477225071,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9088_0_0j0
  · exact n9088_0_0j1
  · exact n9088_0_0j2
  · exact n9088_0_0j3
  · exact n9088_0_0j4
  · exact n9088_0_0j5
  · exact n9088_0_0j6
  · exact n9088_0_0j7
  · exact n9088_0_0j8
  · exact n9088_0_0j9
  · exact n9088_0_0j10
private theorem n9089_0_0j0 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t0
private theorem n9089_0_0j1 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t1
private theorem n9089_0_0j2 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t2
private theorem n9089_0_0j3 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t3
private theorem n9089_0_0j5 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t5
private theorem n9089_0_0j6 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9089_0_0v (fun _ => activeSpan134) n9089_0_0t6
private theorem n9089_0_0j7 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t7
private theorem n9089_0_0j8 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t8
private theorem n9089_0_0j9 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9089_0_0v (by simp) n9089_0_0t9
private theorem n9089_0_0j4 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9089_valid endpointValue9090_valid endpointPass9089_4
private theorem n9089_0_0j10 : SpanFeatureComponent (atomOwner ⟨9089,by decide⟩) 134 (⟨477225071,707788800,by decide,by decide⟩ : ℚ) (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9089_valid endpointValue9090_valid endpointPass9089_10
theorem atomReplay9089 : Numerics.SpanFeatureBounds (atomOwner ⟨9089,by decide⟩) (atomSpan ⟨9089,by decide⟩) (atomLeft ⟨9089,by decide⟩) (atomRight ⟨9089,by decide⟩) := by
  have hs : atomSpan ⟨9089,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9089,by decide⟩ = (⟨477225071,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9089,by decide⟩ = (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9089_0_0j0
  · exact n9089_0_0j1
  · exact n9089_0_0j2
  · exact n9089_0_0j3
  · exact n9089_0_0j4
  · exact n9089_0_0j5
  · exact n9089_0_0j6
  · exact n9089_0_0j7
  · exact n9089_0_0j8
  · exact n9089_0_0j9
  · exact n9089_0_0j10
private theorem n9090_0_0j0 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t0
private theorem n9090_0_0j1 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t1
private theorem n9090_0_0j2 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t2
private theorem n9090_0_0j3 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t3
private theorem n9090_0_0j5 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t5
private theorem n9090_0_0j6 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9090_0_0v (fun _ => activeSpan134) n9090_0_0t6
private theorem n9090_0_0j7 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t7
private theorem n9090_0_0j8 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t8
private theorem n9090_0_0j9 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9090_0_0v (by simp) n9090_0_0t9
private theorem n9090_0_0j4 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9090_valid endpointValue9091_valid endpointPass9090_4
private theorem n9090_0_0j10 : SpanFeatureComponent (atomOwner ⟨9090,by decide⟩) 134 (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) (⟨141403039,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9090_valid endpointValue9091_valid endpointPass9090_10
theorem atomReplay9090 : Numerics.SpanFeatureBounds (atomOwner ⟨9090,by decide⟩) (atomSpan ⟨9090,by decide⟩) (atomLeft ⟨9090,by decide⟩) (atomRight ⟨9090,by decide⟩) := by
  have hs : atomSpan ⟨9090,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9090,by decide⟩ = (⟨1221709243,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9090,by decide⟩ = (⟨141403039,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9090_0_0j0
  · exact n9090_0_0j1
  · exact n9090_0_0j2
  · exact n9090_0_0j3
  · exact n9090_0_0j4
  · exact n9090_0_0j5
  · exact n9090_0_0j6
  · exact n9090_0_0j7
  · exact n9090_0_0j8
  · exact n9090_0_0j9
  · exact n9090_0_0j10
private theorem n9091_0_0j0 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t0
private theorem n9091_0_0j1 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t1
private theorem n9091_0_0j2 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t2
private theorem n9091_0_0j3 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t3
private theorem n9091_0_0j5 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t5
private theorem n9091_0_0j6 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9091_0_0v (fun _ => activeSpan134) n9091_0_0t6
private theorem n9091_0_0j7 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t7
private theorem n9091_0_0j8 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t8
private theorem n9091_0_0j9 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9091_0_0v (by simp) n9091_0_0t9
private theorem n9091_0_0j4 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9091_valid endpointValue9092_valid endpointPass9091_4
private theorem n9091_0_0j10 : SpanFeatureComponent (atomOwner ⟨9091,by decide⟩) 134 (⟨141403039,209715200,by decide,by decide⟩ : ℚ) (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9091_valid endpointValue9092_valid endpointPass9091_10
theorem atomReplay9091 : Numerics.SpanFeatureBounds (atomOwner ⟨9091,by decide⟩) (atomSpan ⟨9091,by decide⟩) (atomLeft ⟨9091,by decide⟩) (atomRight ⟨9091,by decide⟩) := by
  have hs : atomSpan ⟨9091,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9091,by decide⟩ = (⟨141403039,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9091,by decide⟩ = (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9091_0_0j0
  · exact n9091_0_0j1
  · exact n9091_0_0j2
  · exact n9091_0_0j3
  · exact n9091_0_0j4
  · exact n9091_0_0j5
  · exact n9091_0_0j6
  · exact n9091_0_0j7
  · exact n9091_0_0j8
  · exact n9091_0_0j9
  · exact n9091_0_0j10
private theorem n9092_0_0j0 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t0
private theorem n9092_0_0j1 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t1
private theorem n9092_0_0j2 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t2
private theorem n9092_0_0j3 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t3
private theorem n9092_0_0j5 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t5
private theorem n9092_0_0j6 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9092_0_0v (fun _ => activeSpan134) n9092_0_0t6
private theorem n9092_0_0j7 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t7
private theorem n9092_0_0j8 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t8
private theorem n9092_0_0j9 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9092_0_0v (by simp) n9092_0_0t9
private theorem n9092_0_0j4 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9092_valid endpointValue9093_valid endpointPass9092_4
private theorem n9092_0_0j10 : SpanFeatureComponent (atomOwner ⟨9092,by decide⟩) 134 (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) (⟨59655671,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9092_valid endpointValue9093_valid endpointPass9092_10
theorem atomReplay9092 : Numerics.SpanFeatureBounds (atomOwner ⟨9092,by decide⟩) (atomSpan ⟨9092,by decide⟩) (atomLeft ⟨9092,by decide⟩) (atomRight ⟨9092,by decide⟩) := by
  have hs : atomSpan ⟨9092,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9092,by decide⟩ = (⟨6108676117,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9092,by decide⟩ = (⟨59655671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9092_0_0j0
  · exact n9092_0_0j1
  · exact n9092_0_0j2
  · exact n9092_0_0j3
  · exact n9092_0_0j4
  · exact n9092_0_0j5
  · exact n9092_0_0j6
  · exact n9092_0_0j7
  · exact n9092_0_0j8
  · exact n9092_0_0j9
  · exact n9092_0_0j10
private theorem n9093_0_0j0 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t0
private theorem n9093_0_0j1 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t1
private theorem n9093_0_0j2 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t2
private theorem n9093_0_0j3 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t3
private theorem n9093_0_0j5 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t5
private theorem n9093_0_0j6 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9093_0_0v (fun _ => activeSpan134) n9093_0_0t6
private theorem n9093_0_0j7 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t7
private theorem n9093_0_0j8 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t8
private theorem n9093_0_0j9 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9093_0_0v (by simp) n9093_0_0t9
private theorem n9093_0_0j4 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9093_valid endpointValue9094_valid endpointPass9093_4
private theorem n9093_0_0j10 : SpanFeatureComponent (atomOwner ⟨9093,by decide⟩) 134 (⟨59655671,88473600,by decide,by decide⟩ : ℚ) (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9093_valid endpointValue9094_valid endpointPass9093_10
theorem atomReplay9093 : Numerics.SpanFeatureBounds (atomOwner ⟨9093,by decide⟩) (atomSpan ⟨9093,by decide⟩) (atomLeft ⟨9093,by decide⟩) (atomRight ⟨9093,by decide⟩) := by
  have hs : atomSpan ⟨9093,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9093,by decide⟩ = (⟨59655671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9093,by decide⟩ = (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9093_0_0j0
  · exact n9093_0_0j1
  · exact n9093_0_0j2
  · exact n9093_0_0j3
  · exact n9093_0_0j4
  · exact n9093_0_0j5
  · exact n9093_0_0j6
  · exact n9093_0_0j7
  · exact n9093_0_0j8
  · exact n9093_0_0j9
  · exact n9093_0_0j10
private theorem n9094_0_0j0 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t0
private theorem n9094_0_0j1 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t1
private theorem n9094_0_0j2 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t2
private theorem n9094_0_0j3 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t3
private theorem n9094_0_0j5 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t5
private theorem n9094_0_0j6 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9094_0_0v (fun _ => activeSpan134) n9094_0_0t6
private theorem n9094_0_0j7 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t7
private theorem n9094_0_0j8 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t8
private theorem n9094_0_0j9 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9094_0_0v (by simp) n9094_0_0t9
private theorem n9094_0_0j4 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9094_valid endpointValue9095_valid endpointPass9094_4
private theorem n9094_0_0j10 : SpanFeatureComponent (atomOwner ⟨9094,by decide⟩) 134 (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9094_valid endpointValue9095_valid endpointPass9094_10
theorem atomReplay9094 : Numerics.SpanFeatureBounds (atomOwner ⟨9094,by decide⟩) (atomSpan ⟨9094,by decide⟩) (atomLeft ⟨9094,by decide⟩) (atomRight ⟨9094,by decide⟩) := by
  have hs : atomSpan ⟨9094,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9094,by decide⟩ = (⟨1131260197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9094,by decide⟩ = (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9094_0_0j0
  · exact n9094_0_0j1
  · exact n9094_0_0j2
  · exact n9094_0_0j3
  · exact n9094_0_0j4
  · exact n9094_0_0j5
  · exact n9094_0_0j6
  · exact n9094_0_0j7
  · exact n9094_0_0j8
  · exact n9094_0_0j9
  · exact n9094_0_0j10
private theorem n9095_0_0j0 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t0
private theorem n9095_0_0j1 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t1
private theorem n9095_0_0j2 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t2
private theorem n9095_0_0j3 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t3
private theorem n9095_0_0j5 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t5
private theorem n9095_0_0j6 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9095_0_0v (fun _ => activeSpan134) n9095_0_0t6
private theorem n9095_0_0j7 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t7
private theorem n9095_0_0j8 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t8
private theorem n9095_0_0j9 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9095_0_0v (by simp) n9095_0_0t9
private theorem n9095_0_0j4 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9095_valid endpointValue9096_valid endpointPass9095_4
private theorem n9095_0_0j10 : SpanFeatureComponent (atomOwner ⟨9095,by decide⟩) 134 (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9095_valid endpointValue9096_valid endpointPass9095_10
theorem atomReplay9095 : Numerics.SpanFeatureBounds (atomOwner ⟨9095,by decide⟩) (atomSpan ⟨9095,by decide⟩) (atomLeft ⟨9095,by decide⟩) (atomRight ⟨9095,by decide⟩) := by
  have hs : atomSpan ⟨9095,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9095,by decide⟩ = (⟨763608647,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9095,by decide⟩ = (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9095_0_0j0
  · exact n9095_0_0j1
  · exact n9095_0_0j2
  · exact n9095_0_0j3
  · exact n9095_0_0j4
  · exact n9095_0_0j5
  · exact n9095_0_0j6
  · exact n9095_0_0j7
  · exact n9095_0_0j8
  · exact n9095_0_0j9
  · exact n9095_0_0j10
private theorem n9096_0_0j0 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t0
private theorem n9096_0_0j1 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t1
private theorem n9096_0_0j2 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t2
private theorem n9096_0_0j3 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t3
private theorem n9096_0_0j5 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t5
private theorem n9096_0_0j6 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9096_0_0v (fun _ => activeSpan134) n9096_0_0t6
private theorem n9096_0_0j7 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t7
private theorem n9096_0_0j8 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t8
private theorem n9096_0_0j9 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9096_0_0v (by simp) n9096_0_0t9
private theorem n9096_0_0j4 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9096_valid endpointValue9097_valid endpointPass9096_4
private theorem n9096_0_0j10 : SpanFeatureComponent (atomOwner ⟨9096,by decide⟩) 134 (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) (⟨3535299,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9096_valid endpointValue9097_valid endpointPass9096_10
theorem atomReplay9096 : Numerics.SpanFeatureBounds (atomOwner ⟨9096,by decide⟩) (atomSpan ⟨9096,by decide⟩) (atomLeft ⟨9096,by decide⟩) (atomRight ⟨9096,by decide⟩) := by
  have hs : atomSpan ⟨9096,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9096,by decide⟩ = (⟨30544665229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9096,by decide⟩ = (⟨3535299,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9096_0_0j0
  · exact n9096_0_0j1
  · exact n9096_0_0j2
  · exact n9096_0_0j3
  · exact n9096_0_0j4
  · exact n9096_0_0j5
  · exact n9096_0_0j6
  · exact n9096_0_0j7
  · exact n9096_0_0j8
  · exact n9096_0_0j9
  · exact n9096_0_0j10
private theorem n9097_0_0j0 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t0
private theorem n9097_0_0j1 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t1
private theorem n9097_0_0j2 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t2
private theorem n9097_0_0j3 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t3
private theorem n9097_0_0j5 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t5
private theorem n9097_0_0j6 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9097_0_0v (fun _ => activeSpan134) n9097_0_0t6
private theorem n9097_0_0j7 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t7
private theorem n9097_0_0j8 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t8
private theorem n9097_0_0j9 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9097_0_0v (by simp) n9097_0_0t9
private theorem n9097_0_0j4 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9097_valid endpointValue9098_valid endpointPass9097_4
private theorem n9097_0_0j10 : SpanFeatureComponent (atomOwner ⟨9097,by decide⟩) 134 (⟨3535299,5242880,by decide,by decide⟩ : ℚ) (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9097_valid endpointValue9098_valid endpointPass9097_10
theorem atomReplay9097 : Numerics.SpanFeatureBounds (atomOwner ⟨9097,by decide⟩) (atomSpan ⟨9097,by decide⟩) (atomLeft ⟨9097,by decide⟩) (atomRight ⟨9097,by decide⟩) := by
  have hs : atomSpan ⟨9097,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9097,by decide⟩ = (⟨3535299,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9097,by decide⟩ = (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9097_0_0j0
  · exact n9097_0_0j1
  · exact n9097_0_0j2
  · exact n9097_0_0j3
  · exact n9097_0_0j4
  · exact n9097_0_0j5
  · exact n9097_0_0j6
  · exact n9097_0_0j7
  · exact n9097_0_0j8
  · exact n9097_0_0j9
  · exact n9097_0_0j10
private theorem n9098_0_0j0 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t0
private theorem n9098_0_0j1 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t1
private theorem n9098_0_0j2 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t2
private theorem n9098_0_0j3 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t3
private theorem n9098_0_0j5 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t5
private theorem n9098_0_0j6 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9098_0_0v (fun _ => activeSpan134) n9098_0_0t6
private theorem n9098_0_0j7 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t7
private theorem n9098_0_0j8 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t8
private theorem n9098_0_0j9 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9098_0_0v (by simp) n9098_0_0t9
private theorem n9098_0_0j4 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9098_valid endpointValue9099_valid endpointPass9098_4
private theorem n9098_0_0j10 : SpanFeatureComponent (atomOwner ⟨9098,by decide⟩) 134 (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9098_valid endpointValue9099_valid endpointPass9098_10
theorem atomReplay9098 : Numerics.SpanFeatureBounds (atomOwner ⟨9098,by decide⟩) (atomSpan ⟨9098,by decide⟩) (atomLeft ⟨9098,by decide⟩) (atomRight ⟨9098,by decide⟩) := by
  have hs : atomSpan ⟨9098,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9098,by decide⟩ = (⟨30545300267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9098,by decide⟩ = (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9098_0_0j0
  · exact n9098_0_0j1
  · exact n9098_0_0j2
  · exact n9098_0_0j3
  · exact n9098_0_0j4
  · exact n9098_0_0j5
  · exact n9098_0_0j6
  · exact n9098_0_0j7
  · exact n9098_0_0j8
  · exact n9098_0_0j9
  · exact n9098_0_0j10
private theorem n9099_0_0j0 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t0
private theorem n9099_0_0j1 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t1
private theorem n9099_0_0j2 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t2
private theorem n9099_0_0j3 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t3
private theorem n9099_0_0j5 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t5
private theorem n9099_0_0j6 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9099_0_0v (fun _ => activeSpan134) n9099_0_0t6
private theorem n9099_0_0j7 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t7
private theorem n9099_0_0j8 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t8
private theorem n9099_0_0j9 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9099_0_0v (by simp) n9099_0_0t9
private theorem n9099_0_0j4 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9099_valid endpointValue9100_valid endpointPass9099_4
private theorem n9099_0_0j10 : SpanFeatureComponent (atomOwner ⟨9099,by decide⟩) 134 (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) (⟨226266151,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9099_valid endpointValue9100_valid endpointPass9099_10
theorem atomReplay9099 : Numerics.SpanFeatureBounds (atomOwner ⟨9099,by decide⟩) (atomSpan ⟨9099,by decide⟩) (atomLeft ⟨9099,by decide⟩) (atomRight ⟨9099,by decide⟩) := by
  have hs : atomSpan ⟨9099,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9099,by decide⟩ = (⟨3818201993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9099,by decide⟩ = (⟨226266151,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9099_0_0j0
  · exact n9099_0_0j1
  · exact n9099_0_0j2
  · exact n9099_0_0j3
  · exact n9099_0_0j4
  · exact n9099_0_0j5
  · exact n9099_0_0j6
  · exact n9099_0_0j7
  · exact n9099_0_0j8
  · exact n9099_0_0j9
  · exact n9099_0_0j10
private theorem n9100_0_0j0 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t0
private theorem n9100_0_0j1 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t1
private theorem n9100_0_0j2 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t2
private theorem n9100_0_0j3 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t3
private theorem n9100_0_0j5 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t5
private theorem n9100_0_0j6 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9100_0_0v (fun _ => activeSpan134) n9100_0_0t6
private theorem n9100_0_0j7 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t7
private theorem n9100_0_0j8 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t8
private theorem n9100_0_0j9 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9100_0_0v (by simp) n9100_0_0t9
private theorem n9100_0_0j4 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9100_valid endpointValue9101_valid endpointPass9100_4
private theorem n9100_0_0j10 : SpanFeatureComponent (atomOwner ⟨9100,by decide⟩) 134 (⟨226266151,335544320,by decide,by decide⟩ : ℚ) (⟨7457579,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9100_valid endpointValue9101_valid endpointPass9100_10
theorem atomReplay9100 : Numerics.SpanFeatureBounds (atomOwner ⟨9100,by decide⟩) (atomSpan ⟨9100,by decide⟩) (atomLeft ⟨9100,by decide⟩) (atomRight ⟨9100,by decide⟩) := by
  have hs : atomSpan ⟨9100,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9100,by decide⟩ = (⟨226266151,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9100,by decide⟩ = (⟨7457579,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9100_0_0j0
  · exact n9100_0_0j1
  · exact n9100_0_0j2
  · exact n9100_0_0j3
  · exact n9100_0_0j4
  · exact n9100_0_0j5
  · exact n9100_0_0j6
  · exact n9100_0_0j7
  · exact n9100_0_0j8
  · exact n9100_0_0j9
  · exact n9100_0_0j10
private theorem n9101_0_0j0 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t0
private theorem n9101_0_0j1 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t1
private theorem n9101_0_0j2 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t2
private theorem n9101_0_0j3 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t3
private theorem n9101_0_0j5 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t5
private theorem n9101_0_0j6 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9101_0_0v (fun _ => activeSpan134) n9101_0_0t6
private theorem n9101_0_0j7 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t7
private theorem n9101_0_0j8 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t8
private theorem n9101_0_0j9 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9101_0_0v (by simp) n9101_0_0t9
private theorem n9101_0_0j4 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9101_valid endpointValue9102_valid endpointPass9101_4
private theorem n9101_0_0j10 : SpanFeatureComponent (atomOwner ⟨9101,by decide⟩) 134 (⟨7457579,11059200,by decide,by decide⟩ : ℚ) (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9101_valid endpointValue9102_valid endpointPass9101_10
theorem atomReplay9101 : Numerics.SpanFeatureBounds (atomOwner ⟨9101,by decide⟩) (atomSpan ⟨9101,by decide⟩) (atomLeft ⟨9101,by decide⟩) (atomRight ⟨9101,by decide⟩) := by
  have hs : atomSpan ⟨9101,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9101,by decide⟩ = (⟨7457579,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9101,by decide⟩ = (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9101_0_0j0
  · exact n9101_0_0j1
  · exact n9101_0_0j2
  · exact n9101_0_0j3
  · exact n9101_0_0j4
  · exact n9101_0_0j5
  · exact n9101_0_0j6
  · exact n9101_0_0j7
  · exact n9101_0_0j8
  · exact n9101_0_0j9
  · exact n9101_0_0j10
private theorem n9102_0_0j0 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t0
private theorem n9102_0_0j1 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t1
private theorem n9102_0_0j2 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t2
private theorem n9102_0_0j3 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t3
private theorem n9102_0_0j5 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t5
private theorem n9102_0_0j6 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9102_0_0v (fun _ => activeSpan134) n9102_0_0t6
private theorem n9102_0_0j7 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t7
private theorem n9102_0_0j8 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t8
private theorem n9102_0_0j9 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9102_0_0v (by simp) n9102_0_0t9
private theorem n9102_0_0j4 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9102_valid endpointValue9103_valid endpointPass9102_4
private theorem n9102_0_0j10 : SpanFeatureComponent (atomOwner ⟨9102,by decide⟩) 134 (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) (⟨141420677,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9102_valid endpointValue9103_valid endpointPass9102_10
theorem atomReplay9102 : Numerics.SpanFeatureBounds (atomOwner ⟨9102,by decide⟩) (atomSpan ⟨9102,by decide⟩) (atomLeft ⟨9102,by decide⟩) (atomRight ⟨9102,by decide⟩) := by
  have hs : atomSpan ⟨9102,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9102,by decide⟩ = (⟨6109311107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9102,by decide⟩ = (⟨141420677,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9102_0_0j0
  · exact n9102_0_0j1
  · exact n9102_0_0j2
  · exact n9102_0_0j3
  · exact n9102_0_0j4
  · exact n9102_0_0j5
  · exact n9102_0_0j6
  · exact n9102_0_0j7
  · exact n9102_0_0j8
  · exact n9102_0_0j9
  · exact n9102_0_0j10
private theorem n9103_0_0j0 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t0
private theorem n9103_0_0j1 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t1
private theorem n9103_0_0j2 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t2
private theorem n9103_0_0j3 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t3
private theorem n9103_0_0j5 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t5
private theorem n9103_0_0j6 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9103_0_0v (fun _ => activeSpan134) n9103_0_0t6
private theorem n9103_0_0j7 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t7
private theorem n9103_0_0j8 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t8
private theorem n9103_0_0j9 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9103_0_0v (by simp) n9103_0_0t9
private theorem n9103_0_0j4 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9103_valid endpointValue9104_valid endpointPass9103_4
private theorem n9103_0_0j10 : SpanFeatureComponent (atomOwner ⟨9103,by decide⟩) 134 (⟨141420677,209715200,by decide,by decide⟩ : ℚ) (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9103_valid endpointValue9104_valid endpointPass9103_10
theorem atomReplay9103 : Numerics.SpanFeatureBounds (atomOwner ⟨9103,by decide⟩) (atomSpan ⟨9103,by decide⟩) (atomLeft ⟨9103,by decide⟩) (atomRight ⟨9103,by decide⟩) := by
  have hs : atomSpan ⟨9103,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9103,by decide⟩ = (⟨141420677,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9103,by decide⟩ = (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9103_0_0j0
  · exact n9103_0_0j1
  · exact n9103_0_0j2
  · exact n9103_0_0j3
  · exact n9103_0_0j4
  · exact n9103_0_0j5
  · exact n9103_0_0j6
  · exact n9103_0_0j7
  · exact n9103_0_0j8
  · exact n9103_0_0j9
  · exact n9103_0_0j10
private theorem n9104_0_0j0 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t0
private theorem n9104_0_0j1 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t1
private theorem n9104_0_0j2 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t2
private theorem n9104_0_0j3 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t3
private theorem n9104_0_0j5 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t5
private theorem n9104_0_0j6 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9104_0_0v (fun _ => activeSpan134) n9104_0_0t6
private theorem n9104_0_0j7 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t7
private theorem n9104_0_0j8 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t8
private theorem n9104_0_0j9 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9104_0_0v (by simp) n9104_0_0t9
private theorem n9104_0_0j4 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9104_valid endpointValue9105_valid endpointPass9104_4
private theorem n9104_0_0j10 : SpanFeatureComponent (atomOwner ⟨9104,by decide⟩) 134 (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) (⟨95460887,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9104_valid endpointValue9105_valid endpointPass9104_10
theorem atomReplay9104 : Numerics.SpanFeatureBounds (atomOwner ⟨9104,by decide⟩) (atomSpan ⟨9104,by decide⟩) (atomLeft ⟨9104,by decide⟩) (atomRight ⟨9104,by decide⟩) := by
  have hs : atomSpan ⟨9104,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9104,by decide⟩ = (⟨30547175669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9104,by decide⟩ = (⟨95460887,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9104_0_0j0
  · exact n9104_0_0j1
  · exact n9104_0_0j2
  · exact n9104_0_0j3
  · exact n9104_0_0j4
  · exact n9104_0_0j5
  · exact n9104_0_0j6
  · exact n9104_0_0j7
  · exact n9104_0_0j8
  · exact n9104_0_0j9
  · exact n9104_0_0j10
private theorem n9105_0_0j0 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t0
private theorem n9105_0_0j1 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t1
private theorem n9105_0_0j2 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t2
private theorem n9105_0_0j3 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t3
private theorem n9105_0_0j5 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t5
private theorem n9105_0_0j6 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9105_0_0v (fun _ => activeSpan134) n9105_0_0t6
private theorem n9105_0_0j7 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t7
private theorem n9105_0_0j8 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t8
private theorem n9105_0_0j9 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9105_0_0v (by simp) n9105_0_0t9
private theorem n9105_0_0j4 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9105_valid endpointValue9106_valid endpointPass9105_4
private theorem n9105_0_0j10 : SpanFeatureComponent (atomOwner ⟨9105,by decide⟩) 134 (⟨95460887,141557760,by decide,by decide⟩ : ℚ) (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9105_valid endpointValue9106_valid endpointPass9105_10
theorem atomReplay9105 : Numerics.SpanFeatureBounds (atomOwner ⟨9105,by decide⟩) (atomSpan ⟨9105,by decide⟩) (atomLeft ⟨9105,by decide⟩) (atomRight ⟨9105,by decide⟩) := by
  have hs : atomSpan ⟨9105,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9105,by decide⟩ = (⟨95460887,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9105,by decide⟩ = (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9105_0_0j0
  · exact n9105_0_0j1
  · exact n9105_0_0j2
  · exact n9105_0_0j3
  · exact n9105_0_0j4
  · exact n9105_0_0j5
  · exact n9105_0_0j6
  · exact n9105_0_0j7
  · exact n9105_0_0j8
  · exact n9105_0_0j9
  · exact n9105_0_0j10
private theorem n9106_0_0j0 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t0
private theorem n9106_0_0j1 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t1
private theorem n9106_0_0j2 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t2
private theorem n9106_0_0j3 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t3
private theorem n9106_0_0j5 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t5
private theorem n9106_0_0j6 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9106_0_0v (fun _ => activeSpan134) n9106_0_0t6
private theorem n9106_0_0j7 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t7
private theorem n9106_0_0j8 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t8
private theorem n9106_0_0j9 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9106_0_0v (by simp) n9106_0_0t9
private theorem n9106_0_0j4 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9106_valid endpointValue9107_valid endpointPass9106_4
private theorem n9106_0_0j10 : SpanFeatureComponent (atomOwner ⟨9106,by decide⟩) 134 (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9106_valid endpointValue9107_valid endpointPass9106_10
theorem atomReplay9106 : Numerics.SpanFeatureBounds (atomOwner ⟨9106,by decide⟩) (atomSpan ⟨9106,by decide⟩) (atomLeft ⟨9106,by decide⟩) (atomRight ⟨9106,by decide⟩) := by
  have hs : atomSpan ⟨9106,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9106,by decide⟩ = (⟨1131399657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9106,by decide⟩ = (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9106_0_0j0
  · exact n9106_0_0j1
  · exact n9106_0_0j2
  · exact n9106_0_0j3
  · exact n9106_0_0j4
  · exact n9106_0_0j5
  · exact n9106_0_0j6
  · exact n9106_0_0j7
  · exact n9106_0_0j8
  · exact n9106_0_0j9
  · exact n9106_0_0j10
private theorem n9107_0_0j0 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t0
private theorem n9107_0_0j1 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t1
private theorem n9107_0_0j2 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t2
private theorem n9107_0_0j3 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t3
private theorem n9107_0_0j5 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t5
private theorem n9107_0_0j6 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9107_0_0v (fun _ => activeSpan134) n9107_0_0t6
private theorem n9107_0_0j7 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t7
private theorem n9107_0_0j8 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t8
private theorem n9107_0_0j9 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9107_0_0v (by simp) n9107_0_0t9
private theorem n9107_0_0j4 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9107_valid endpointValue9108_valid endpointPass9107_4
private theorem n9107_0_0j10 : SpanFeatureComponent (atomOwner ⟨9107,by decide⟩) 134 (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9107_valid endpointValue9108_valid endpointPass9107_10
theorem atomReplay9107 : Numerics.SpanFeatureBounds (atomOwner ⟨9107,by decide⟩) (atomSpan ⟨9107,by decide⟩) (atomLeft ⟨9107,by decide⟩) (atomRight ⟨9107,by decide⟩) := by
  have hs : atomSpan ⟨9107,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9107,by decide⟩ = (⟨763702409,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9107,by decide⟩ = (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9107_0_0j0
  · exact n9107_0_0j1
  · exact n9107_0_0j2
  · exact n9107_0_0j3
  · exact n9107_0_0j4
  · exact n9107_0_0j5
  · exact n9107_0_0j6
  · exact n9107_0_0j7
  · exact n9107_0_0j8
  · exact n9107_0_0j9
  · exact n9107_0_0j10
private theorem n9108_0_0j0 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t0
private theorem n9108_0_0j1 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t1
private theorem n9108_0_0j2 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t2
private theorem n9108_0_0j3 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t3
private theorem n9108_0_0j5 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t5
private theorem n9108_0_0j6 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9108_0_0v (fun _ => activeSpan134) n9108_0_0t6
private theorem n9108_0_0j7 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t7
private theorem n9108_0_0j8 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t8
private theorem n9108_0_0j9 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9108_0_0v (by simp) n9108_0_0t9
private theorem n9108_0_0j4 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9108_valid endpointValue9109_valid endpointPass9108_4
private theorem n9108_0_0j10 : SpanFeatureComponent (atomOwner ⟨9108,by decide⟩) 134 (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) (⟨2209831,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9108_valid endpointValue9109_valid endpointPass9108_10
theorem atomReplay9108 : Numerics.SpanFeatureBounds (atomOwner ⟨9108,by decide⟩) (atomSpan ⟨9108,by decide⟩) (atomLeft ⟨9108,by decide⟩) (atomRight ⟨9108,by decide⟩) := by
  have hs : atomSpan ⟨9108,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9108,by decide⟩ = (⟨30548400697,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9108,by decide⟩ = (⟨2209831,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9108_0_0j0
  · exact n9108_0_0j1
  · exact n9108_0_0j2
  · exact n9108_0_0j3
  · exact n9108_0_0j4
  · exact n9108_0_0j5
  · exact n9108_0_0j6
  · exact n9108_0_0j7
  · exact n9108_0_0j8
  · exact n9108_0_0j9
  · exact n9108_0_0j10
private theorem n9109_0_0j0 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t0
private theorem n9109_0_0j1 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t1
private theorem n9109_0_0j2 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t2
private theorem n9109_0_0j3 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t3
private theorem n9109_0_0j5 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t5
private theorem n9109_0_0j6 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9109_0_0v (fun _ => activeSpan134) n9109_0_0t6
private theorem n9109_0_0j7 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t7
private theorem n9109_0_0j8 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t8
private theorem n9109_0_0j9 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9109_0_0v (by simp) n9109_0_0t9
private theorem n9109_0_0j4 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9109_valid endpointValue9110_valid endpointPass9109_4
private theorem n9109_0_0j10 : SpanFeatureComponent (atomOwner ⟨9109,by decide⟩) 134 (⟨2209831,3276800,by decide,by decide⟩ : ℚ) (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9109_valid endpointValue9110_valid endpointPass9109_10
theorem atomReplay9109 : Numerics.SpanFeatureBounds (atomOwner ⟨9109,by decide⟩) (atomSpan ⟨9109,by decide⟩) (atomLeft ⟨9109,by decide⟩) (atomRight ⟨9109,by decide⟩) := by
  have hs : atomSpan ⟨9109,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9109,by decide⟩ = (⟨2209831,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9109,by decide⟩ = (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9109_0_0j0
  · exact n9109_0_0j1
  · exact n9109_0_0j2
  · exact n9109_0_0j3
  · exact n9109_0_0j4
  · exact n9109_0_0j5
  · exact n9109_0_0j6
  · exact n9109_0_0j7
  · exact n9109_0_0j8
  · exact n9109_0_0j9
  · exact n9109_0_0j10
private theorem n9110_0_0j0 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t0
private theorem n9110_0_0j1 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t1
private theorem n9110_0_0j2 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t2
private theorem n9110_0_0j3 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t3
private theorem n9110_0_0j5 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t5
private theorem n9110_0_0j6 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9110_0_0v (fun _ => activeSpan134) n9110_0_0t6
private theorem n9110_0_0j7 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t7
private theorem n9110_0_0j8 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t8
private theorem n9110_0_0j9 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9110_0_0v (by simp) n9110_0_0t9
private theorem n9110_0_0j4 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9110_valid endpointValue9111_valid endpointPass9110_4
private theorem n9110_0_0j10 : SpanFeatureComponent (atomOwner ⟨9110,by decide⟩) 134 (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9110_valid endpointValue9111_valid endpointPass9110_10
theorem atomReplay9110 : Numerics.SpanFeatureBounds (atomOwner ⟨9110,by decide⟩) (atomSpan ⟨9110,by decide⟩) (atomLeft ⟨9110,by decide⟩) (atomRight ⟨9110,by decide⟩) := by
  have hs : atomSpan ⟨9110,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9110,by decide⟩ = (⟨6109801099,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9110,by decide⟩ = (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9110_0_0j0
  · exact n9110_0_0j1
  · exact n9110_0_0j2
  · exact n9110_0_0j3
  · exact n9110_0_0j4
  · exact n9110_0_0j5
  · exact n9110_0_0j6
  · exact n9110_0_0j7
  · exact n9110_0_0j8
  · exact n9110_0_0j9
  · exact n9110_0_0j10
private theorem n9111_0_0j0 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t0
private theorem n9111_0_0j1 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t1
private theorem n9111_0_0j2 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t2
private theorem n9111_0_0j3 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t3
private theorem n9111_0_0j5 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t5
private theorem n9111_0_0j6 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9111_0_0v (fun _ => activeSpan134) n9111_0_0t6
private theorem n9111_0_0j7 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t7
private theorem n9111_0_0j8 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t8
private theorem n9111_0_0j9 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9111_0_0v (by simp) n9111_0_0t9
private theorem n9111_0_0j4 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9111_valid endpointValue9112_valid endpointPass9111_4
private theorem n9111_0_0j10 : SpanFeatureComponent (atomOwner ⟨9111,by decide⟩) 134 (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) (⟨477342233,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9111_valid endpointValue9112_valid endpointPass9111_10
theorem atomReplay9111 : Numerics.SpanFeatureBounds (atomOwner ⟨9111,by decide⟩) (atomSpan ⟨9111,by decide⟩) (atomLeft ⟨9111,by decide⟩) (atomRight ⟨9111,by decide⟩) := by
  have hs : atomSpan ⟨9111,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9111,by decide⟩ = (⟨3818663243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9111,by decide⟩ = (⟨477342233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9111_0_0j0
  · exact n9111_0_0j1
  · exact n9111_0_0j2
  · exact n9111_0_0j3
  · exact n9111_0_0j4
  · exact n9111_0_0j5
  · exact n9111_0_0j6
  · exact n9111_0_0j7
  · exact n9111_0_0j8
  · exact n9111_0_0j9
  · exact n9111_0_0j10
private theorem n9112_0_0j0 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t0
private theorem n9112_0_0j1 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t1
private theorem n9112_0_0j2 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t2
private theorem n9112_0_0j3 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t3
private theorem n9112_0_0j5 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t5
private theorem n9112_0_0j6 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9112_0_0v (fun _ => activeSpan134) n9112_0_0t6
private theorem n9112_0_0j7 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t7
private theorem n9112_0_0j8 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t8
private theorem n9112_0_0j9 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9112_0_0v (by simp) n9112_0_0t9
private theorem n9112_0_0j4 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9112_valid endpointValue9113_valid endpointPass9112_4
private theorem n9112_0_0j10 : SpanFeatureComponent (atomOwner ⟨9112,by decide⟩) 134 (⟨477342233,707788800,by decide,by decide⟩ : ℚ) (⟨5657499,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9112_valid endpointValue9113_valid endpointPass9112_10
theorem atomReplay9112 : Numerics.SpanFeatureBounds (atomOwner ⟨9112,by decide⟩) (atomSpan ⟨9112,by decide⟩) (atomLeft ⟨9112,by decide⟩) (atomRight ⟨9112,by decide⟩) := by
  have hs : atomSpan ⟨9112,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9112,by decide⟩ = (⟨477342233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9112,by decide⟩ = (⟨5657499,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9112_0_0j0
  · exact n9112_0_0j1
  · exact n9112_0_0j2
  · exact n9112_0_0j3
  · exact n9112_0_0j4
  · exact n9112_0_0j5
  · exact n9112_0_0j6
  · exact n9112_0_0j7
  · exact n9112_0_0j8
  · exact n9112_0_0j9
  · exact n9112_0_0j10
private theorem n9113_0_0j0 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t0
private theorem n9113_0_0j1 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t1
private theorem n9113_0_0j2 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t2
private theorem n9113_0_0j3 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t3
private theorem n9113_0_0j5 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t5
private theorem n9113_0_0j6 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9113_0_0v (fun _ => activeSpan134) n9113_0_0t6
private theorem n9113_0_0j7 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t7
private theorem n9113_0_0j8 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t8
private theorem n9113_0_0j9 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9113_0_0v (by simp) n9113_0_0t9
private theorem n9113_0_0j4 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9113_valid endpointValue9114_valid endpointPass9113_4
private theorem n9113_0_0j10 : SpanFeatureComponent (atomOwner ⟨9113,by decide⟩) 134 (⟨5657499,8388608,by decide,by decide⟩ : ℚ) (⟨186469,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9113_valid endpointValue9114_valid endpointPass9113_10
theorem atomReplay9113 : Numerics.SpanFeatureBounds (atomOwner ⟨9113,by decide⟩) (atomSpan ⟨9113,by decide⟩) (atomLeft ⟨9113,by decide⟩) (atomRight ⟨9113,by decide⟩) := by
  have hs : atomSpan ⟨9113,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9113,by decide⟩ = (⟨5657499,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9113,by decide⟩ = (⟨186469,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9113_0_0j0
  · exact n9113_0_0j1
  · exact n9113_0_0j2
  · exact n9113_0_0j3
  · exact n9113_0_0j4
  · exact n9113_0_0j5
  · exact n9113_0_0j6
  · exact n9113_0_0j7
  · exact n9113_0_0j8
  · exact n9113_0_0j9
  · exact n9113_0_0j10
private theorem n9114_0_0j0 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t0
private theorem n9114_0_0j1 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t1
private theorem n9114_0_0j2 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t2
private theorem n9114_0_0j3 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t3
private theorem n9114_0_0j5 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t5
private theorem n9114_0_0j6 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9114_0_0v (fun _ => activeSpan134) n9114_0_0t6
private theorem n9114_0_0j7 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t7
private theorem n9114_0_0j8 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t8
private theorem n9114_0_0j9 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9114_0_0v (by simp) n9114_0_0t9
private theorem n9114_0_0j4 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9114_valid endpointValue9115_valid endpointPass9114_4
private theorem n9114_0_0j10 : SpanFeatureComponent (atomOwner ⟨9114,by decide⟩) 134 (⟨186469,276480,by decide,by decide⟩ : ℚ) (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9114_valid endpointValue9115_valid endpointPass9114_10
theorem atomReplay9114 : Numerics.SpanFeatureBounds (atomOwner ⟨9114,by decide⟩) (atomSpan ⟨9114,by decide⟩) (atomLeft ⟨9114,by decide⟩) (atomRight ⟨9114,by decide⟩) := by
  have hs : atomSpan ⟨9114,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9114,by decide⟩ = (⟨186469,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9114,by decide⟩ = (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9114_0_0j0
  · exact n9114_0_0j1
  · exact n9114_0_0j2
  · exact n9114_0_0j3
  · exact n9114_0_0j4
  · exact n9114_0_0j5
  · exact n9114_0_0j6
  · exact n9114_0_0j7
  · exact n9114_0_0j8
  · exact n9114_0_0j9
  · exact n9114_0_0j10
private theorem n9115_0_0j0 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t0
private theorem n9115_0_0j1 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t1
private theorem n9115_0_0j2 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t2
private theorem n9115_0_0j3 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t3
private theorem n9115_0_0j5 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t5
private theorem n9115_0_0j6 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9115_0_0v (fun _ => activeSpan134) n9115_0_0t6
private theorem n9115_0_0j7 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t7
private theorem n9115_0_0j8 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t8
private theorem n9115_0_0j9 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9115_0_0v (by simp) n9115_0_0t9
private theorem n9115_0_0j4 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9115_valid endpointValue9116_valid endpointPass9115_4
private theorem n9115_0_0j10 : SpanFeatureComponent (atomOwner ⟨9115,by decide⟩) 134 (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) (⟨17680693,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9115_valid endpointValue9116_valid endpointPass9115_10
theorem atomReplay9115 : Numerics.SpanFeatureBounds (atomOwner ⟨9115,by decide⟩) (atomSpan ⟨9115,by decide⟩) (atomLeft ⟨9115,by decide⟩) (atomRight ⟨9115,by decide⟩) := by
  have hs : atomSpan ⟨9115,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9115,by decide⟩ = (⟨3818957743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9115,by decide⟩ = (⟨17680693,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9115_0_0j0
  · exact n9115_0_0j1
  · exact n9115_0_0j2
  · exact n9115_0_0j3
  · exact n9115_0_0j4
  · exact n9115_0_0j5
  · exact n9115_0_0j6
  · exact n9115_0_0j7
  · exact n9115_0_0j8
  · exact n9115_0_0j9
  · exact n9115_0_0j10
private theorem n9116_0_0j0 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t0
private theorem n9116_0_0j1 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t1
private theorem n9116_0_0j2 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t2
private theorem n9116_0_0j3 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t3
private theorem n9116_0_0j5 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t5
private theorem n9116_0_0j6 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9116_0_0v (fun _ => activeSpan134) n9116_0_0t6
private theorem n9116_0_0j7 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t7
private theorem n9116_0_0j8 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t8
private theorem n9116_0_0j9 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9116_0_0v (by simp) n9116_0_0t9
private theorem n9116_0_0j4 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9116_valid endpointValue9117_valid endpointPass9116_4
private theorem n9116_0_0j10 : SpanFeatureComponent (atomOwner ⟨9116,by decide⟩) 134 (⟨17680693,26214400,by decide,by decide⟩ : ℚ) (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9116_valid endpointValue9117_valid endpointPass9116_10
theorem atomReplay9116 : Numerics.SpanFeatureBounds (atomOwner ⟨9116,by decide⟩) (atomSpan ⟨9116,by decide⟩) (atomLeft ⟨9116,by decide⟩) (atomRight ⟨9116,by decide⟩) := by
  have hs : atomSpan ⟨9116,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9116,by decide⟩ = (⟨17680693,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9116,by decide⟩ = (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9116_0_0j0
  · exact n9116_0_0j1
  · exact n9116_0_0j2
  · exact n9116_0_0j3
  · exact n9116_0_0j4
  · exact n9116_0_0j5
  · exact n9116_0_0j6
  · exact n9116_0_0j7
  · exact n9116_0_0j8
  · exact n9116_0_0j9
  · exact n9116_0_0j10
private theorem n9117_0_0j0 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t0
private theorem n9117_0_0j1 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t1
private theorem n9117_0_0j2 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t2
private theorem n9117_0_0j3 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t3
private theorem n9117_0_0j5 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t5
private theorem n9117_0_0j6 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9117_0_0v (fun _ => activeSpan134) n9117_0_0t6
private theorem n9117_0_0j7 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t7
private theorem n9117_0_0j8 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t8
private theorem n9117_0_0j9 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9117_0_0v (by simp) n9117_0_0t9
private theorem n9117_0_0j4 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9117_valid endpointValue9118_valid endpointPass9117_4
private theorem n9117_0_0j10 : SpanFeatureComponent (atomOwner ⟨9117,by decide⟩) 134 (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) (⟨11934911,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9117_valid endpointValue9118_valid endpointPass9117_10
theorem atomReplay9117 : Numerics.SpanFeatureBounds (atomOwner ⟨9117,by decide⟩) (atomSpan ⟨9117,by decide⟩) (atomLeft ⟨9117,by decide⟩) (atomRight ⟨9117,by decide⟩) := by
  have hs : atomSpan ⟨9117,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9117,by decide⟩ = (⟨3819100949,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9117,by decide⟩ = (⟨11934911,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9117_0_0j0
  · exact n9117_0_0j1
  · exact n9117_0_0j2
  · exact n9117_0_0j3
  · exact n9117_0_0j4
  · exact n9117_0_0j5
  · exact n9117_0_0j6
  · exact n9117_0_0j7
  · exact n9117_0_0j8
  · exact n9117_0_0j9
  · exact n9117_0_0j10
private theorem n9118_0_0j0 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t0
private theorem n9118_0_0j1 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t1
private theorem n9118_0_0j2 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t2
private theorem n9118_0_0j3 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t3
private theorem n9118_0_0j5 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t5
private theorem n9118_0_0j6 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9118_0_0v (fun _ => activeSpan134) n9118_0_0t6
private theorem n9118_0_0j7 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t7
private theorem n9118_0_0j8 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t8
private theorem n9118_0_0j9 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9118_0_0v (by simp) n9118_0_0t9
private theorem n9118_0_0j4 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9118_valid endpointValue9119_valid endpointPass9118_4
private theorem n9118_0_0j10 : SpanFeatureComponent (atomOwner ⟨9118,by decide⟩) 134 (⟨11934911,17694720,by decide,by decide⟩ : ℚ) (⟨28290677,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9118_valid endpointValue9119_valid endpointPass9118_10
theorem atomReplay9118 : Numerics.SpanFeatureBounds (atomOwner ⟨9118,by decide⟩) (atomSpan ⟨9118,by decide⟩) (atomLeft ⟨9118,by decide⟩) (atomRight ⟨9118,by decide⟩) := by
  have hs : atomSpan ⟨9118,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9118,by decide⟩ = (⟨11934911,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9118,by decide⟩ = (⟨28290677,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9118_0_0j0
  · exact n9118_0_0j1
  · exact n9118_0_0j2
  · exact n9118_0_0j3
  · exact n9118_0_0j4
  · exact n9118_0_0j5
  · exact n9118_0_0j6
  · exact n9118_0_0j7
  · exact n9118_0_0j8
  · exact n9118_0_0j9
  · exact n9118_0_0j10
private theorem n9119_0_0j0 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t0
private theorem n9119_0_0j1 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t1
private theorem n9119_0_0j2 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t2
private theorem n9119_0_0j3 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t3
private theorem n9119_0_0j5 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t5
private theorem n9119_0_0j6 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9119_0_0v (fun _ => activeSpan134) n9119_0_0t6
private theorem n9119_0_0j7 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t7
private theorem n9119_0_0j8 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t8
private theorem n9119_0_0j9 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9119_0_0v (by simp) n9119_0_0t9
private theorem n9119_0_0j4 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9119_valid endpointValue9120_valid endpointPass9119_4
private theorem n9119_0_0j10 : SpanFeatureComponent (atomOwner ⟨9119,by decide⟩) 134 (⟨28290677,41943040,by decide,by decide⟩ : ℚ) (⟨477413821,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9119_valid endpointValue9120_valid endpointPass9119_10
theorem atomReplay9119 : Numerics.SpanFeatureBounds (atomOwner ⟨9119,by decide⟩) (atomSpan ⟨9119,by decide⟩) (atomLeft ⟨9119,by decide⟩) (atomRight ⟨9119,by decide⟩) := by
  have hs : atomSpan ⟨9119,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9119,by decide⟩ = (⟨28290677,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9119,by decide⟩ = (⟨477413821,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9119_0_0j0
  · exact n9119_0_0j1
  · exact n9119_0_0j2
  · exact n9119_0_0j3
  · exact n9119_0_0j4
  · exact n9119_0_0j5
  · exact n9119_0_0j6
  · exact n9119_0_0j7
  · exact n9119_0_0j8
  · exact n9119_0_0j9
  · exact n9119_0_0j10

theorem replayPart284 : CoversIndices AtomReplayed 9088 9120 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9088 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9088
  · intro h
    exact atomReplay9089
  · intro h
    exact atomReplay9090
  · intro h
    exact atomReplay9091
  · intro h
    exact atomReplay9092
  · intro h
    exact atomReplay9093
  · intro h
    exact atomReplay9094
  · intro h
    exact atomReplay9095
  · intro h
    exact atomReplay9096
  · intro h
    exact atomReplay9097
  · intro h
    exact atomReplay9098
  · intro h
    exact atomReplay9099
  · intro h
    exact atomReplay9100
  · intro h
    exact atomReplay9101
  · intro h
    exact atomReplay9102
  · intro h
    exact atomReplay9103
  · intro h
    exact atomReplay9104
  · intro h
    exact atomReplay9105
  · intro h
    exact atomReplay9106
  · intro h
    exact atomReplay9107
  · intro h
    exact atomReplay9108
  · intro h
    exact atomReplay9109
  · intro h
    exact atomReplay9110
  · intro h
    exact atomReplay9111
  · intro h
    exact atomReplay9112
  · intro h
    exact atomReplay9113
  · intro h
    exact atomReplay9114
  · intro h
    exact atomReplay9115
  · intro h
    exact atomReplay9116
  · intro h
    exact atomReplay9117
  · intro h
    exact atomReplay9118
  · intro h
    exact atomReplay9119
end Frankl.CertificateFeature
