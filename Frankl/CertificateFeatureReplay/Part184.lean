import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part184
import Frankl.CertificateFeatureReplay.Part182
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5888_0_0j0 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t0
private theorem n5888_0_0j1 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t1
private theorem n5888_0_0j2 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t2
private theorem n5888_0_0j3 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t3
private theorem n5888_0_0j5 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t5
private theorem n5888_0_0j6 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5888_0_0v (fun _ => activeSpan129) n5888_0_0t6
private theorem n5888_0_0j7 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t7
private theorem n5888_0_0j8 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t8
private theorem n5888_0_0j9 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5888_0_0v (by simp) n5888_0_0t9
private theorem n5888_0_0j4 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5888_valid endpointValue5889_valid endpointPass5888_4
private theorem n5888_0_0j10 : SpanFeatureComponent (atomOwner ⟨5888,by decide⟩) 129 (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5888_valid endpointValue5889_valid endpointPass5888_10
theorem atomReplay5888 : Numerics.SpanFeatureBounds (atomOwner ⟨5888,by decide⟩) (atomSpan ⟨5888,by decide⟩) (atomLeft ⟨5888,by decide⟩) (atomRight ⟨5888,by decide⟩) := by
  have hs : atomSpan ⟨5888,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5888,by decide⟩ = (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5888,by decide⟩ = (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5888_0_0j0
  · exact n5888_0_0j1
  · exact n5888_0_0j2
  · exact n5888_0_0j3
  · exact n5888_0_0j4
  · exact n5888_0_0j5
  · exact n5888_0_0j6
  · exact n5888_0_0j7
  · exact n5888_0_0j8
  · exact n5888_0_0j9
  · exact n5888_0_0j10
private theorem n5889_0_0j0 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t0
private theorem n5889_0_0j1 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t1
private theorem n5889_0_0j2 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t2
private theorem n5889_0_0j3 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t3
private theorem n5889_0_0j5 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t5
private theorem n5889_0_0j6 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5889_0_0v (fun _ => activeSpan129) n5889_0_0t6
private theorem n5889_0_0j7 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t7
private theorem n5889_0_0j8 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t8
private theorem n5889_0_0j9 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5889_0_0v (by simp) n5889_0_0t9
private theorem n5889_0_0j4 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5889_valid endpointValue5890_valid endpointPass5889_4
private theorem n5889_0_0j10 : SpanFeatureComponent (atomOwner ⟨5889,by decide⟩) 129 (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5889_valid endpointValue5890_valid endpointPass5889_10
theorem atomReplay5889 : Numerics.SpanFeatureBounds (atomOwner ⟨5889,by decide⟩) (atomSpan ⟨5889,by decide⟩) (atomLeft ⟨5889,by decide⟩) (atomRight ⟨5889,by decide⟩) := by
  have hs : atomSpan ⟨5889,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5889,by decide⟩ = (⟨734077447,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5889,by decide⟩ = (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5889_0_0j0
  · exact n5889_0_0j1
  · exact n5889_0_0j2
  · exact n5889_0_0j3
  · exact n5889_0_0j4
  · exact n5889_0_0j5
  · exact n5889_0_0j6
  · exact n5889_0_0j7
  · exact n5889_0_0j8
  · exact n5889_0_0j9
  · exact n5889_0_0j10
private theorem n5890_0_0j0 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t0
private theorem n5890_0_0j1 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t1
private theorem n5890_0_0j2 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t2
private theorem n5890_0_0j3 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t3
private theorem n5890_0_0j5 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t5
private theorem n5890_0_0j6 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5890_0_0v (fun _ => activeSpan129) n5890_0_0t6
private theorem n5890_0_0j7 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t7
private theorem n5890_0_0j8 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t8
private theorem n5890_0_0j9 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5890_0_0v (by simp) n5890_0_0t9
private theorem n5890_0_0j4 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5890_valid endpointValue5891_valid endpointPass5890_4
private theorem n5890_0_0j10 : SpanFeatureComponent (atomOwner ⟨5890,by decide⟩) 129 (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) (⟨458811701,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5890_valid endpointValue5891_valid endpointPass5890_10
theorem atomReplay5890 : Numerics.SpanFeatureBounds (atomOwner ⟨5890,by decide⟩) (atomSpan ⟨5890,by decide⟩) (atomLeft ⟨5890,by decide⟩) (atomRight ⟨5890,by decide⟩) := by
  have hs : atomSpan ⟨5890,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5890,by decide⟩ = (⟨1087537911,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5890,by decide⟩ = (⟨458811701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5890_0_0j0
  · exact n5890_0_0j1
  · exact n5890_0_0j2
  · exact n5890_0_0j3
  · exact n5890_0_0j4
  · exact n5890_0_0j5
  · exact n5890_0_0j6
  · exact n5890_0_0j7
  · exact n5890_0_0j8
  · exact n5890_0_0j9
  · exact n5890_0_0j10
private theorem n5891_0_0j0 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t0
private theorem n5891_0_0j1 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t1
private theorem n5891_0_0j2 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t2
private theorem n5891_0_0j3 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t3
private theorem n5891_0_0j5 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t5
private theorem n5891_0_0j6 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5891_0_0v (fun _ => activeSpan129) n5891_0_0t6
private theorem n5891_0_0j7 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t7
private theorem n5891_0_0j8 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t8
private theorem n5891_0_0j9 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5891_0_0v (by simp) n5891_0_0t9
private theorem n5891_0_0j4 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5891_valid endpointValue5892_valid endpointPass5891_4
private theorem n5891_0_0j10 : SpanFeatureComponent (atomOwner ⟨5891,by decide⟩) 129 (⟨458811701,707788800,by decide,by decide⟩ : ℚ) (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5891_valid endpointValue5892_valid endpointPass5891_10
theorem atomReplay5891 : Numerics.SpanFeatureBounds (atomOwner ⟨5891,by decide⟩) (atomSpan ⟨5891,by decide⟩) (atomLeft ⟨5891,by decide⟩) (atomRight ⟨5891,by decide⟩) := by
  have hs : atomSpan ⟨5891,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5891,by decide⟩ = (⟨458811701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5891,by decide⟩ = (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5891_0_0j0
  · exact n5891_0_0j1
  · exact n5891_0_0j2
  · exact n5891_0_0j3
  · exact n5891_0_0j4
  · exact n5891_0_0j5
  · exact n5891_0_0j6
  · exact n5891_0_0j7
  · exact n5891_0_0j8
  · exact n5891_0_0j9
  · exact n5891_0_0j10
private theorem n5892_0_0j0 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t0
private theorem n5892_0_0j1 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t1
private theorem n5892_0_0j2 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t2
private theorem n5892_0_0j3 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t3
private theorem n5892_0_0j5 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t5
private theorem n5892_0_0j6 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5892_0_0v (fun _ => activeSpan129) n5892_0_0t6
private theorem n5892_0_0j7 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t7
private theorem n5892_0_0j8 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t8
private theorem n5892_0_0j9 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5892_0_0v (by simp) n5892_0_0t9
private theorem n5892_0_0j4 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5892_valid endpointValue5893_valid endpointPass5892_4
private theorem n5892_0_0j10 : SpanFeatureComponent (atomOwner ⟨5892,by decide⟩) 129 (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) (⟨135948139,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5892_valid endpointValue5893_valid endpointPass5892_10
theorem atomReplay5892 : Numerics.SpanFeatureBounds (atomOwner ⟨5892,by decide⟩) (atomSpan ⟨5892,by decide⟩) (atomLeft ⟨5892,by decide⟩) (atomRight ⟨5892,by decide⟩) := by
  have hs : atomSpan ⟨5892,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5892,by decide⟩ = (⟨1174574947,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5892,by decide⟩ = (⟨135948139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5892_0_0j0
  · exact n5892_0_0j1
  · exact n5892_0_0j2
  · exact n5892_0_0j3
  · exact n5892_0_0j4
  · exact n5892_0_0j5
  · exact n5892_0_0j6
  · exact n5892_0_0j7
  · exact n5892_0_0j8
  · exact n5892_0_0j9
  · exact n5892_0_0j10
private theorem n5893_0_0j0 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t0
private theorem n5893_0_0j1 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t1
private theorem n5893_0_0j2 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t2
private theorem n5893_0_0j3 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t3
private theorem n5893_0_0j5 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t5
private theorem n5893_0_0j6 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5893_0_0v (fun _ => activeSpan129) n5893_0_0t6
private theorem n5893_0_0j7 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t7
private theorem n5893_0_0j8 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t8
private theorem n5893_0_0j9 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5893_0_0v (by simp) n5893_0_0t9
private theorem n5893_0_0j4 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5893_valid endpointValue5894_valid endpointPass5893_4
private theorem n5893_0_0j10 : SpanFeatureComponent (atomOwner ⟨5893,by decide⟩) 129 (⟨135948139,209715200,by decide,by decide⟩ : ℚ) (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5893_valid endpointValue5894_valid endpointPass5893_10
theorem atomReplay5893 : Numerics.SpanFeatureBounds (atomOwner ⟨5893,by decide⟩) (atomSpan ⟨5893,by decide⟩) (atomLeft ⟨5893,by decide⟩) (atomRight ⟨5893,by decide⟩) := by
  have hs : atomSpan ⟨5893,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5893,by decide⟩ = (⟨135948139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5893,by decide⟩ = (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5893_0_0j0
  · exact n5893_0_0j1
  · exact n5893_0_0j2
  · exact n5893_0_0j3
  · exact n5893_0_0j4
  · exact n5893_0_0j5
  · exact n5893_0_0j6
  · exact n5893_0_0j7
  · exact n5893_0_0j8
  · exact n5893_0_0j9
  · exact n5893_0_0j10
private theorem n5894_0_0j0 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t0
private theorem n5894_0_0j1 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t1
private theorem n5894_0_0j2 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t2
private theorem n5894_0_0j3 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t3
private theorem n5894_0_0j5 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t5
private theorem n5894_0_0j6 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5894_0_0v (fun _ => activeSpan129) n5894_0_0t6
private theorem n5894_0_0j7 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t7
private theorem n5894_0_0j8 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t8
private theorem n5894_0_0j9 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5894_0_0v (by simp) n5894_0_0t9
private theorem n5894_0_0j4 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5894_valid endpointValue5895_valid endpointPass5894_4
private theorem n5894_0_0j10 : SpanFeatureComponent (atomOwner ⟨5894,by decide⟩) 129 (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) (⟨7169347,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5894_valid endpointValue5895_valid endpointPass5894_10
theorem atomReplay5894 : Numerics.SpanFeatureBounds (atomOwner ⟨5894,by decide⟩) (atomSpan ⟨5894,by decide⟩) (atomLeft ⟨5894,by decide⟩) (atomRight ⟨5894,by decide⟩) := by
  have hs : atomSpan ⟨5894,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5894,by decide⟩ = (⟨5873044381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5894,by decide⟩ = (⟨7169347,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5894_0_0j0
  · exact n5894_0_0j1
  · exact n5894_0_0j2
  · exact n5894_0_0j3
  · exact n5894_0_0j4
  · exact n5894_0_0j5
  · exact n5894_0_0j6
  · exact n5894_0_0j7
  · exact n5894_0_0j8
  · exact n5894_0_0j9
  · exact n5894_0_0j10
private theorem n5895_0_0j0 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t0
private theorem n5895_0_0j1 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t1
private theorem n5895_0_0j2 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t2
private theorem n5895_0_0j3 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t3
private theorem n5895_0_0j5 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t5
private theorem n5895_0_0j6 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5895_0_0v (fun _ => activeSpan129) n5895_0_0t6
private theorem n5895_0_0j7 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t7
private theorem n5895_0_0j8 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t8
private theorem n5895_0_0j9 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5895_0_0v (by simp) n5895_0_0t9
private theorem n5895_0_0j4 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5895_valid endpointValue5896_valid endpointPass5895_4
private theorem n5895_0_0j10 : SpanFeatureComponent (atomOwner ⟨5895,by decide⟩) 129 (⟨7169347,11059200,by decide,by decide⟩ : ℚ) (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5895_valid endpointValue5896_valid endpointPass5895_10
theorem atomReplay5895 : Numerics.SpanFeatureBounds (atomOwner ⟨5895,by decide⟩) (atomSpan ⟨5895,by decide⟩) (atomLeft ⟨5895,by decide⟩) (atomRight ⟨5895,by decide⟩) := by
  have hs : atomSpan ⟨5895,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5895,by decide⟩ = (⟨7169347,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5895,by decide⟩ = (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5895_0_0j0
  · exact n5895_0_0j1
  · exact n5895_0_0j2
  · exact n5895_0_0j3
  · exact n5895_0_0j4
  · exact n5895_0_0j5
  · exact n5895_0_0j6
  · exact n5895_0_0j7
  · exact n5895_0_0j8
  · exact n5895_0_0j9
  · exact n5895_0_0j10
private theorem n5896_0_0j0 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t0
private theorem n5896_0_0j1 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t1
private theorem n5896_0_0j2 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t2
private theorem n5896_0_0j3 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t3
private theorem n5896_0_0j5 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t5
private theorem n5896_0_0j6 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5896_0_0v (fun _ => activeSpan129) n5896_0_0t6
private theorem n5896_0_0j7 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t7
private theorem n5896_0_0j8 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t8
private theorem n5896_0_0j9 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5896_0_0v (by simp) n5896_0_0t9
private theorem n5896_0_0j4 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5896_valid endpointValue5897_valid endpointPass5896_4
private theorem n5896_0_0j10 : SpanFeatureComponent (atomOwner ⟨5896,by decide⟩) 129 (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5896_valid endpointValue5897_valid endpointPass5896_10
theorem atomReplay5896 : Numerics.SpanFeatureBounds (atomOwner ⟨5896,by decide⟩) (atomSpan ⟨5896,by decide⟩) (atomLeft ⟨5896,by decide⟩) (atomRight ⟨5896,by decide⟩) := by
  have hs : atomSpan ⟨5896,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5896,by decide⟩ = (⟨1087632157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5896,by decide⟩ = (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5896_0_0j0
  · exact n5896_0_0j1
  · exact n5896_0_0j2
  · exact n5896_0_0j3
  · exact n5896_0_0j4
  · exact n5896_0_0j5
  · exact n5896_0_0j6
  · exact n5896_0_0j7
  · exact n5896_0_0j8
  · exact n5896_0_0j9
  · exact n5896_0_0j10
private theorem n5897_0_0j0 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t0
private theorem n5897_0_0j1 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t1
private theorem n5897_0_0j2 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t2
private theorem n5897_0_0j3 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t3
private theorem n5897_0_0j5 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t5
private theorem n5897_0_0j6 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5897_0_0v (fun _ => activeSpan129) n5897_0_0t6
private theorem n5897_0_0j7 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t7
private theorem n5897_0_0j8 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t8
private theorem n5897_0_0j9 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5897_0_0v (by simp) n5897_0_0t9
private theorem n5897_0_0j4 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5897_valid endpointValue5898_valid endpointPass5897_4
private theorem n5897_0_0j10 : SpanFeatureComponent (atomOwner ⟨5897,by decide⟩) 129 (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5897_valid endpointValue5898_valid endpointPass5897_10
theorem atomReplay5897 : Numerics.SpanFeatureBounds (atomOwner ⟨5897,by decide⟩) (atomSpan ⟨5897,by decide⟩) (atomLeft ⟨5897,by decide⟩) (atomRight ⟨5897,by decide⟩) := by
  have hs : atomSpan ⟨5897,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5897,by decide⟩ = (⟨734162267,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5897,by decide⟩ = (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5897_0_0j0
  · exact n5897_0_0j1
  · exact n5897_0_0j2
  · exact n5897_0_0j3
  · exact n5897_0_0j4
  · exact n5897_0_0j5
  · exact n5897_0_0j6
  · exact n5897_0_0j7
  · exact n5897_0_0j8
  · exact n5897_0_0j9
  · exact n5897_0_0j10
private theorem n5898_0_0j0 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t0
private theorem n5898_0_0j1 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t1
private theorem n5898_0_0j2 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t2
private theorem n5898_0_0j3 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t3
private theorem n5898_0_0j5 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t5
private theorem n5898_0_0j6 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5898_0_0v (fun _ => activeSpan129) n5898_0_0t6
private theorem n5898_0_0j7 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t7
private theorem n5898_0_0j8 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t8
private theorem n5898_0_0j9 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5898_0_0v (by simp) n5898_0_0t9
private theorem n5898_0_0j4 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5898_valid endpointValue5899_valid endpointPass5898_4
private theorem n5898_0_0j10 : SpanFeatureComponent (atomOwner ⟨5898,by decide⟩) 129 (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) (⟨3398997,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5898_valid endpointValue5899_valid endpointPass5898_10
theorem atomReplay5898 : Numerics.SpanFeatureBounds (atomOwner ⟨5898,by decide⟩) (atomSpan ⟨5898,by decide⟩) (atomLeft ⟨5898,by decide⟩) (atomRight ⟨5898,by decide⟩) := by
  have hs : atomSpan ⟨5898,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5898,by decide⟩ = (⟨29366912629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5898,by decide⟩ = (⟨3398997,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5898_0_0j0
  · exact n5898_0_0j1
  · exact n5898_0_0j2
  · exact n5898_0_0j3
  · exact n5898_0_0j4
  · exact n5898_0_0j5
  · exact n5898_0_0j6
  · exact n5898_0_0j7
  · exact n5898_0_0j8
  · exact n5898_0_0j9
  · exact n5898_0_0j10
private theorem n5899_0_0j0 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t0
private theorem n5899_0_0j1 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t1
private theorem n5899_0_0j2 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t2
private theorem n5899_0_0j3 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t3
private theorem n5899_0_0j5 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t5
private theorem n5899_0_0j6 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5899_0_0v (fun _ => activeSpan129) n5899_0_0t6
private theorem n5899_0_0j7 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t7
private theorem n5899_0_0j8 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t8
private theorem n5899_0_0j9 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5899_0_0v (by simp) n5899_0_0t9
private theorem n5899_0_0j4 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5899_valid endpointValue5900_valid endpointPass5899_4
private theorem n5899_0_0j10 : SpanFeatureComponent (atomOwner ⟨5899,by decide⟩) 129 (⟨3398997,5242880,by decide,by decide⟩ : ℚ) (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5899_valid endpointValue5900_valid endpointPass5899_10
theorem atomReplay5899 : Numerics.SpanFeatureBounds (atomOwner ⟨5899,by decide⟩) (atomSpan ⟨5899,by decide⟩) (atomLeft ⟨5899,by decide⟩) (atomRight ⟨5899,by decide⟩) := by
  have hs : atomSpan ⟨5899,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5899,by decide⟩ = (⟨3398997,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5899,by decide⟩ = (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5899_0_0j0
  · exact n5899_0_0j1
  · exact n5899_0_0j2
  · exact n5899_0_0j3
  · exact n5899_0_0j4
  · exact n5899_0_0j5
  · exact n5899_0_0j6
  · exact n5899_0_0j7
  · exact n5899_0_0j8
  · exact n5899_0_0j9
  · exact n5899_0_0j10
private theorem n5900_0_0j0 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t0
private theorem n5900_0_0j1 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t1
private theorem n5900_0_0j2 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t2
private theorem n5900_0_0j3 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t3
private theorem n5900_0_0j5 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t5
private theorem n5900_0_0j6 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5900_0_0v (fun _ => activeSpan129) n5900_0_0t6
private theorem n5900_0_0j7 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t7
private theorem n5900_0_0j8 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t8
private theorem n5900_0_0j9 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5900_0_0v (by simp) n5900_0_0t9
private theorem n5900_0_0j4 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5900_valid endpointValue5901_valid endpointPass5900_4
private theorem n5900_0_0j10 : SpanFeatureComponent (atomOwner ⟨5900,by decide⟩) 129 (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5900_valid endpointValue5901_valid endpointPass5900_10
theorem atomReplay5900 : Numerics.SpanFeatureBounds (atomOwner ⟨5900,by decide⟩) (atomSpan ⟨5900,by decide⟩) (atomLeft ⟨5900,by decide⟩) (atomRight ⟨5900,by decide⟩) := by
  have hs : atomSpan ⟨5900,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5900,by decide⟩ = (⟨29367755027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5900,by decide⟩ = (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5900_0_0j0
  · exact n5900_0_0j1
  · exact n5900_0_0j2
  · exact n5900_0_0j3
  · exact n5900_0_0j4
  · exact n5900_0_0j5
  · exact n5900_0_0j6
  · exact n5900_0_0j7
  · exact n5900_0_0j8
  · exact n5900_0_0j9
  · exact n5900_0_0j10
private theorem n5901_0_0j0 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t0
private theorem n5901_0_0j1 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t1
private theorem n5901_0_0j2 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t2
private theorem n5901_0_0j3 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t3
private theorem n5901_0_0j5 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t5
private theorem n5901_0_0j6 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5901_0_0v (fun _ => activeSpan129) n5901_0_0t6
private theorem n5901_0_0j7 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t7
private theorem n5901_0_0j8 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t8
private theorem n5901_0_0j9 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5901_0_0v (by simp) n5901_0_0t9
private theorem n5901_0_0j4 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5901_valid endpointValue5902_valid endpointPass5901_4
private theorem n5901_0_0j10 : SpanFeatureComponent (atomOwner ⟨5901,by decide⟩) 129 (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) (⟨217545151,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5901_valid endpointValue5902_valid endpointPass5901_10
theorem atomReplay5901 : Numerics.SpanFeatureBounds (atomOwner ⟨5901,by decide⟩) (atomSpan ⟨5901,by decide⟩) (atomLeft ⟨5901,by decide⟩) (atomRight ⟨5901,by decide⟩) := by
  have hs : atomSpan ⟨5901,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5901,by decide⟩ = (⟨3671021933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5901,by decide⟩ = (⟨217545151,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5901_0_0j0
  · exact n5901_0_0j1
  · exact n5901_0_0j2
  · exact n5901_0_0j3
  · exact n5901_0_0j4
  · exact n5901_0_0j5
  · exact n5901_0_0j6
  · exact n5901_0_0j7
  · exact n5901_0_0j8
  · exact n5901_0_0j9
  · exact n5901_0_0j10
private theorem n5902_0_0j0 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t0
private theorem n5902_0_0j1 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t1
private theorem n5902_0_0j2 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t2
private theorem n5902_0_0j3 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t3
private theorem n5902_0_0j5 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t5
private theorem n5902_0_0j6 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5902_0_0v (fun _ => activeSpan129) n5902_0_0t6
private theorem n5902_0_0j7 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t7
private theorem n5902_0_0j8 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t8
private theorem n5902_0_0j9 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5902_0_0v (by simp) n5902_0_0t9
private theorem n5902_0_0j4 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5902_valid endpointValue5903_valid endpointPass5902_4
private theorem n5902_0_0j10 : SpanFeatureComponent (atomOwner ⟨5902,by decide⟩) 129 (⟨217545151,335544320,by decide,by decide⟩ : ℚ) (⟨57361357,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5902_valid endpointValue5903_valid endpointPass5902_10
theorem atomReplay5902 : Numerics.SpanFeatureBounds (atomOwner ⟨5902,by decide⟩) (atomSpan ⟨5902,by decide⟩) (atomLeft ⟨5902,by decide⟩) (atomRight ⟨5902,by decide⟩) := by
  have hs : atomSpan ⟨5902,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5902,by decide⟩ = (⟨217545151,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5902,by decide⟩ = (⟨57361357,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5902_0_0j0
  · exact n5902_0_0j1
  · exact n5902_0_0j2
  · exact n5902_0_0j3
  · exact n5902_0_0j4
  · exact n5902_0_0j5
  · exact n5902_0_0j6
  · exact n5902_0_0j7
  · exact n5902_0_0j8
  · exact n5902_0_0j9
  · exact n5902_0_0j10
private theorem n5903_0_0j0 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t0
private theorem n5903_0_0j1 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t1
private theorem n5903_0_0j2 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t2
private theorem n5903_0_0j3 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t3
private theorem n5903_0_0j5 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t5
private theorem n5903_0_0j6 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5903_0_0v (fun _ => activeSpan129) n5903_0_0t6
private theorem n5903_0_0j7 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t7
private theorem n5903_0_0j8 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t8
private theorem n5903_0_0j9 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5903_0_0v (by simp) n5903_0_0t9
private theorem n5903_0_0j4 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5903_valid endpointValue5904_valid endpointPass5903_4
private theorem n5903_0_0j10 : SpanFeatureComponent (atomOwner ⟨5903,by decide⟩) 129 (⟨57361357,88473600,by decide,by decide⟩ : ℚ) (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5903_valid endpointValue5904_valid endpointPass5903_10
theorem atomReplay5903 : Numerics.SpanFeatureBounds (atomOwner ⟨5903,by decide⟩) (atomSpan ⟨5903,by decide⟩) (atomLeft ⟨5903,by decide⟩) (atomRight ⟨5903,by decide⟩) := by
  have hs : atomSpan ⟨5903,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5903,by decide⟩ = (⟨57361357,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5903,by decide⟩ = (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5903_0_0j0
  · exact n5903_0_0j1
  · exact n5903_0_0j2
  · exact n5903_0_0j3
  · exact n5903_0_0j4
  · exact n5903_0_0j5
  · exact n5903_0_0j6
  · exact n5903_0_0j7
  · exact n5903_0_0j8
  · exact n5903_0_0j9
  · exact n5903_0_0j10
private theorem n5904_0_0j0 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t0
private theorem n5904_0_0j1 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t1
private theorem n5904_0_0j2 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t2
private theorem n5904_0_0j3 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t3
private theorem n5904_0_0j5 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t5
private theorem n5904_0_0j6 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5904_0_0v (fun _ => activeSpan129) n5904_0_0t6
private theorem n5904_0_0j7 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t7
private theorem n5904_0_0j8 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t8
private theorem n5904_0_0j9 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5904_0_0v (by simp) n5904_0_0t9
private theorem n5904_0_0j4 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5904_valid endpointValue5905_valid endpointPass5904_4
private theorem n5904_0_0j10 : SpanFeatureComponent (atomOwner ⟨5904,by decide⟩) 129 (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) (⟨135971537,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5904_valid endpointValue5905_valid endpointPass5904_10
theorem atomReplay5904 : Numerics.SpanFeatureBounds (atomOwner ⟨5904,by decide⟩) (atomSpan ⟨5904,by decide⟩) (atomLeft ⟨5904,by decide⟩) (atomRight ⟨5904,by decide⟩) := by
  have hs : atomSpan ⟨5904,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5904,by decide⟩ = (⟨5873886731,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5904,by decide⟩ = (⟨135971537,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5904_0_0j0
  · exact n5904_0_0j1
  · exact n5904_0_0j2
  · exact n5904_0_0j3
  · exact n5904_0_0j4
  · exact n5904_0_0j5
  · exact n5904_0_0j6
  · exact n5904_0_0j7
  · exact n5904_0_0j8
  · exact n5904_0_0j9
  · exact n5904_0_0j10
private theorem n5905_0_0j0 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t0
private theorem n5905_0_0j1 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t1
private theorem n5905_0_0j2 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t2
private theorem n5905_0_0j3 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t3
private theorem n5905_0_0j5 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t5
private theorem n5905_0_0j6 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5905_0_0v (fun _ => activeSpan129) n5905_0_0t6
private theorem n5905_0_0j7 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t7
private theorem n5905_0_0j8 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t8
private theorem n5905_0_0j9 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5905_0_0v (by simp) n5905_0_0t9
private theorem n5905_0_0j4 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5905_valid endpointValue5906_valid endpointPass5905_4
private theorem n5905_0_0j10 : SpanFeatureComponent (atomOwner ⟨5905,by decide⟩) 129 (⟨135971537,209715200,by decide,by decide⟩ : ℚ) (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5905_valid endpointValue5906_valid endpointPass5905_10
theorem atomReplay5905 : Numerics.SpanFeatureBounds (atomOwner ⟨5905,by decide⟩) (atomSpan ⟨5905,by decide⟩) (atomLeft ⟨5905,by decide⟩) (atomRight ⟨5905,by decide⟩) := by
  have hs : atomSpan ⟨5905,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5905,by decide⟩ = (⟨135971537,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5905,by decide⟩ = (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5905_0_0j0
  · exact n5905_0_0j1
  · exact n5905_0_0j2
  · exact n5905_0_0j3
  · exact n5905_0_0j4
  · exact n5905_0_0j5
  · exact n5905_0_0j6
  · exact n5905_0_0j7
  · exact n5905_0_0j8
  · exact n5905_0_0j9
  · exact n5905_0_0j10
private theorem n5906_0_0j0 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t0
private theorem n5906_0_0j1 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t1
private theorem n5906_0_0j2 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t2
private theorem n5906_0_0j3 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t3
private theorem n5906_0_0j5 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t5
private theorem n5906_0_0j6 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5906_0_0v (fun _ => activeSpan129) n5906_0_0t6
private theorem n5906_0_0j7 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t7
private theorem n5906_0_0j8 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t8
private theorem n5906_0_0j9 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5906_0_0v (by simp) n5906_0_0t9
private theorem n5906_0_0j4 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5906_valid endpointValue5907_valid endpointPass5906_4
private theorem n5906_0_0j10 : SpanFeatureComponent (atomOwner ⟨5906,by decide⟩) 129 (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) (⟨91783397,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5906_valid endpointValue5907_valid endpointPass5906_10
theorem atomReplay5906 : Numerics.SpanFeatureBounds (atomOwner ⟨5906,by decide⟩) (atomSpan ⟨5906,by decide⟩) (atomLeft ⟨5906,by decide⟩) (atomRight ⟨5906,by decide⟩) := by
  have hs : atomSpan ⟨5906,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5906,by decide⟩ = (⟨29370269789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5906,by decide⟩ = (⟨91783397,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5906_0_0j0
  · exact n5906_0_0j1
  · exact n5906_0_0j2
  · exact n5906_0_0j3
  · exact n5906_0_0j4
  · exact n5906_0_0j5
  · exact n5906_0_0j6
  · exact n5906_0_0j7
  · exact n5906_0_0j8
  · exact n5906_0_0j9
  · exact n5906_0_0j10
private theorem n5907_0_0j0 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t0
private theorem n5907_0_0j1 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t1
private theorem n5907_0_0j2 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t2
private theorem n5907_0_0j3 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t3
private theorem n5907_0_0j5 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t5
private theorem n5907_0_0j6 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5907_0_0v (fun _ => activeSpan129) n5907_0_0t6
private theorem n5907_0_0j7 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t7
private theorem n5907_0_0j8 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t8
private theorem n5907_0_0j9 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5907_0_0v (by simp) n5907_0_0t9
private theorem n5907_0_0j4 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5907_valid endpointValue5908_valid endpointPass5907_4
private theorem n5907_0_0j10 : SpanFeatureComponent (atomOwner ⟨5907,by decide⟩) 129 (⟨91783397,141557760,by decide,by decide⟩ : ℚ) (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5907_valid endpointValue5908_valid endpointPass5907_10
theorem atomReplay5907 : Numerics.SpanFeatureBounds (atomOwner ⟨5907,by decide⟩) (atomSpan ⟨5907,by decide⟩) (atomLeft ⟨5907,by decide⟩) (atomRight ⟨5907,by decide⟩) := by
  have hs : atomSpan ⟨5907,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5907,by decide⟩ = (⟨91783397,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5907,by decide⟩ = (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5907_0_0j0
  · exact n5907_0_0j1
  · exact n5907_0_0j2
  · exact n5907_0_0j3
  · exact n5907_0_0j4
  · exact n5907_0_0j5
  · exact n5907_0_0j6
  · exact n5907_0_0j7
  · exact n5907_0_0j8
  · exact n5907_0_0j9
  · exact n5907_0_0j10
private theorem n5908_0_0j0 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t0
private theorem n5908_0_0j1 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t1
private theorem n5908_0_0j2 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t2
private theorem n5908_0_0j3 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t3
private theorem n5908_0_0j5 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t5
private theorem n5908_0_0j6 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5908_0_0v (fun _ => activeSpan129) n5908_0_0t6
private theorem n5908_0_0j7 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t7
private theorem n5908_0_0j8 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t8
private theorem n5908_0_0j9 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5908_0_0v (by simp) n5908_0_0t9
private theorem n5908_0_0j4 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5908_valid endpointValue5909_valid endpointPass5908_4
private theorem n5908_0_0j10 : SpanFeatureComponent (atomOwner ⟨5908,by decide⟩) 129 (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5908_valid endpointValue5909_valid endpointPass5908_10
theorem atomReplay5908 : Numerics.SpanFeatureBounds (atomOwner ⟨5908,by decide⟩) (atomSpan ⟨5908,by decide⟩) (atomLeft ⟨5908,by decide⟩) (atomRight ⟨5908,by decide⟩) := by
  have hs : atomSpan ⟨5908,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5908,by decide⟩ = (⟨1087818657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5908,by decide⟩ = (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5908_0_0j0
  · exact n5908_0_0j1
  · exact n5908_0_0j2
  · exact n5908_0_0j3
  · exact n5908_0_0j4
  · exact n5908_0_0j5
  · exact n5908_0_0j6
  · exact n5908_0_0j7
  · exact n5908_0_0j8
  · exact n5908_0_0j9
  · exact n5908_0_0j10
private theorem n5909_0_0j0 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t0
private theorem n5909_0_0j1 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t1
private theorem n5909_0_0j2 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t2
private theorem n5909_0_0j3 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t3
private theorem n5909_0_0j5 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t5
private theorem n5909_0_0j6 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5909_0_0v (fun _ => activeSpan129) n5909_0_0t6
private theorem n5909_0_0j7 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t7
private theorem n5909_0_0j8 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t8
private theorem n5909_0_0j9 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5909_0_0v (by simp) n5909_0_0t9
private theorem n5909_0_0j4 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5909_valid endpointValue5910_valid endpointPass5909_4
private theorem n5909_0_0j10 : SpanFeatureComponent (atomOwner ⟨5909,by decide⟩) 129 (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5909_valid endpointValue5910_valid endpointPass5909_10
theorem atomReplay5909 : Numerics.SpanFeatureBounds (atomOwner ⟨5909,by decide⟩) (atomSpan ⟨5909,by decide⟩) (atomLeft ⟨5909,by decide⟩) (atomRight ⟨5909,by decide⟩) := by
  have hs : atomSpan ⟨5909,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5909,by decide⟩ = (⟨734287997,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5909,by decide⟩ = (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5909_0_0j0
  · exact n5909_0_0j1
  · exact n5909_0_0j2
  · exact n5909_0_0j3
  · exact n5909_0_0j4
  · exact n5909_0_0j5
  · exact n5909_0_0j6
  · exact n5909_0_0j7
  · exact n5909_0_0j8
  · exact n5909_0_0j9
  · exact n5909_0_0j10
private theorem n5910_0_0j0 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t0
private theorem n5910_0_0j1 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t1
private theorem n5910_0_0j2 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t2
private theorem n5910_0_0j3 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t3
private theorem n5910_0_0j5 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t5
private theorem n5910_0_0j6 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5910_0_0v (fun _ => activeSpan129) n5910_0_0t6
private theorem n5910_0_0j7 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t7
private theorem n5910_0_0j8 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t8
private theorem n5910_0_0j9 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5910_0_0v (by simp) n5910_0_0t9
private theorem n5910_0_0j4 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5910_valid endpointValue5911_valid endpointPass5910_4
private theorem n5910_0_0j10 : SpanFeatureComponent (atomOwner ⟨5910,by decide⟩) 129 (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) (⟨33199,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5910_valid endpointValue5911_valid endpointPass5910_10
theorem atomReplay5910 : Numerics.SpanFeatureBounds (atomOwner ⟨5910,by decide⟩) (atomSpan ⟨5910,by decide⟩) (atomLeft ⟨5910,by decide⟩) (atomRight ⟨5910,by decide⟩) := by
  have hs : atomSpan ⟨5910,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5910,by decide⟩ = (⟨29371935457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5910,by decide⟩ = (⟨33199,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5910_0_0j0
  · exact n5910_0_0j1
  · exact n5910_0_0j2
  · exact n5910_0_0j3
  · exact n5910_0_0j4
  · exact n5910_0_0j5
  · exact n5910_0_0j6
  · exact n5910_0_0j7
  · exact n5910_0_0j8
  · exact n5910_0_0j9
  · exact n5910_0_0j10
private theorem n5911_0_0j0 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t0
private theorem n5911_0_0j1 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t1
private theorem n5911_0_0j2 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t2
private theorem n5911_0_0j3 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t3
private theorem n5911_0_0j5 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t5
private theorem n5911_0_0j6 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5911_0_0v (fun _ => activeSpan129) n5911_0_0t6
private theorem n5911_0_0j7 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t7
private theorem n5911_0_0j8 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t8
private theorem n5911_0_0j9 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5911_0_0v (by simp) n5911_0_0t9
private theorem n5911_0_0j4 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5911_valid endpointValue5912_valid endpointPass5911_4
private theorem n5911_0_0j10 : SpanFeatureComponent (atomOwner ⟨5911,by decide⟩) 129 (⟨33199,51200,by decide,by decide⟩ : ℚ) (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5911_valid endpointValue5912_valid endpointPass5911_10
theorem atomReplay5911 : Numerics.SpanFeatureBounds (atomOwner ⟨5911,by decide⟩) (atomSpan ⟨5911,by decide⟩) (atomLeft ⟨5911,by decide⟩) (atomRight ⟨5911,by decide⟩) := by
  have hs : atomSpan ⟨5911,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5911,by decide⟩ = (⟨33199,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5911,by decide⟩ = (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5911_0_0j0
  · exact n5911_0_0j1
  · exact n5911_0_0j2
  · exact n5911_0_0j3
  · exact n5911_0_0j4
  · exact n5911_0_0j5
  · exact n5911_0_0j6
  · exact n5911_0_0j7
  · exact n5911_0_0j8
  · exact n5911_0_0j9
  · exact n5911_0_0j10
private theorem n5912_0_0j0 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t0
private theorem n5912_0_0j1 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t1
private theorem n5912_0_0j2 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t2
private theorem n5912_0_0j3 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t3
private theorem n5912_0_0j5 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t5
private theorem n5912_0_0j6 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5912_0_0v (fun _ => activeSpan129) n5912_0_0t6
private theorem n5912_0_0j7 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t7
private theorem n5912_0_0j8 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t8
private theorem n5912_0_0j9 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5912_0_0v (by simp) n5912_0_0t9
private theorem n5912_0_0j4 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5912_valid endpointValue5913_valid endpointPass5912_4
private theorem n5912_0_0j10 : SpanFeatureComponent (atomOwner ⟨5912,by decide⟩) 129 (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5912_valid endpointValue5913_valid endpointPass5912_10
theorem atomReplay5912 : Numerics.SpanFeatureBounds (atomOwner ⟨5912,by decide⟩) (atomSpan ⟨5912,by decide⟩) (atomLeft ⟨5912,by decide⟩) (atomRight ⟨5912,by decide⟩) := by
  have hs : atomSpan ⟨5912,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5912,by decide⟩ = (⟨5874552979,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5912,by decide⟩ = (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5912_0_0j0
  · exact n5912_0_0j1
  · exact n5912_0_0j2
  · exact n5912_0_0j3
  · exact n5912_0_0j4
  · exact n5912_0_0j5
  · exact n5912_0_0j6
  · exact n5912_0_0j7
  · exact n5912_0_0j8
  · exact n5912_0_0j9
  · exact n5912_0_0j10
private theorem n5913_0_0j0 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t0
private theorem n5913_0_0j1 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t1
private theorem n5913_0_0j2 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t2
private theorem n5913_0_0j3 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t3
private theorem n5913_0_0j5 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t5
private theorem n5913_0_0j6 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5913_0_0v (fun _ => activeSpan129) n5913_0_0t6
private theorem n5913_0_0j7 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t7
private theorem n5913_0_0j8 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t8
private theorem n5913_0_0j9 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5913_0_0v (by simp) n5913_0_0t9
private theorem n5913_0_0j4 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5913_valid endpointValue5914_valid endpointPass5913_4
private theorem n5913_0_0j10 : SpanFeatureComponent (atomOwner ⟨5913,by decide⟩) 129 (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) (⟨217582163,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5913_valid endpointValue5914_valid endpointPass5913_10
theorem atomReplay5913 : Numerics.SpanFeatureBounds (atomOwner ⟨5913,by decide⟩) (atomSpan ⟨5913,by decide⟩) (atomLeft ⟨5913,by decide⟩) (atomRight ⟨5913,by decide⟩) := by
  have hs : atomSpan ⟨5913,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5913,by decide⟩ = (⟨3671647343,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5913,by decide⟩ = (⟨217582163,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5913_0_0j0
  · exact n5913_0_0j1
  · exact n5913_0_0j2
  · exact n5913_0_0j3
  · exact n5913_0_0j4
  · exact n5913_0_0j5
  · exact n5913_0_0j6
  · exact n5913_0_0j7
  · exact n5913_0_0j8
  · exact n5913_0_0j9
  · exact n5913_0_0j10
private theorem n5914_0_0j0 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t0
private theorem n5914_0_0j1 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t1
private theorem n5914_0_0j2 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t2
private theorem n5914_0_0j3 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t3
private theorem n5914_0_0j5 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t5
private theorem n5914_0_0j6 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5914_0_0v (fun _ => activeSpan129) n5914_0_0t6
private theorem n5914_0_0j7 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t7
private theorem n5914_0_0j8 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t8
private theorem n5914_0_0j9 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5914_0_0v (by simp) n5914_0_0t9
private theorem n5914_0_0j4 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5914_valid endpointValue5915_valid endpointPass5914_4
private theorem n5914_0_0j10 : SpanFeatureComponent (atomOwner ⟨5914,by decide⟩) 129 (⟨217582163,335544320,by decide,by decide⟩ : ℚ) (⟨458968823,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5914_valid endpointValue5915_valid endpointPass5914_10
theorem atomReplay5914 : Numerics.SpanFeatureBounds (atomOwner ⟨5914,by decide⟩) (atomSpan ⟨5914,by decide⟩) (atomLeft ⟨5914,by decide⟩) (atomRight ⟨5914,by decide⟩) := by
  have hs : atomSpan ⟨5914,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5914,by decide⟩ = (⟨217582163,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5914,by decide⟩ = (⟨458968823,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5914_0_0j0
  · exact n5914_0_0j1
  · exact n5914_0_0j2
  · exact n5914_0_0j3
  · exact n5914_0_0j4
  · exact n5914_0_0j5
  · exact n5914_0_0j6
  · exact n5914_0_0j7
  · exact n5914_0_0j8
  · exact n5914_0_0j9
  · exact n5914_0_0j10
private theorem n5915_0_0j0 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t0
private theorem n5915_0_0j1 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t1
private theorem n5915_0_0j2 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t2
private theorem n5915_0_0j3 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t3
private theorem n5915_0_0j5 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t5
private theorem n5915_0_0j6 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5915_0_0v (fun _ => activeSpan129) n5915_0_0t6
private theorem n5915_0_0j7 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t7
private theorem n5915_0_0j8 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t8
private theorem n5915_0_0j9 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5915_0_0v (by simp) n5915_0_0t9
private theorem n5915_0_0j4 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5915_valid endpointValue5916_valid endpointPass5915_4
private theorem n5915_0_0j10 : SpanFeatureComponent (atomOwner ⟨5915,by decide⟩) 129 (⟨458968823,707788800,by decide,by decide⟩ : ℚ) (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5915_valid endpointValue5916_valid endpointPass5915_10
theorem atomReplay5915 : Numerics.SpanFeatureBounds (atomOwner ⟨5915,by decide⟩) (atomSpan ⟨5915,by decide⟩) (atomLeft ⟨5915,by decide⟩) (atomRight ⟨5915,by decide⟩) := by
  have hs : atomSpan ⟨5915,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5915,by decide⟩ = (⟨458968823,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5915,by decide⟩ = (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5915_0_0j0
  · exact n5915_0_0j1
  · exact n5915_0_0j2
  · exact n5915_0_0j3
  · exact n5915_0_0j4
  · exact n5915_0_0j5
  · exact n5915_0_0j6
  · exact n5915_0_0j7
  · exact n5915_0_0j8
  · exact n5915_0_0j9
  · exact n5915_0_0j10
private theorem n5916_0_0j0 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t0
private theorem n5916_0_0j1 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t1
private theorem n5916_0_0j2 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t2
private theorem n5916_0_0j3 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t3
private theorem n5916_0_0j5 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t5
private theorem n5916_0_0j6 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5916_0_0v (fun _ => activeSpan129) n5916_0_0t6
private theorem n5916_0_0j7 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t7
private theorem n5916_0_0j8 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t8
private theorem n5916_0_0j9 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5916_0_0v (by simp) n5916_0_0t9
private theorem n5916_0_0j4 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5916_valid endpointValue5917_valid endpointPass5916_4
private theorem n5916_0_0j10 : SpanFeatureComponent (atomOwner ⟨5916,by decide⟩) 129 (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) (⟨5439783,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5916_valid endpointValue5917_valid endpointPass5916_10
theorem atomReplay5916 : Numerics.SpanFeatureBounds (atomOwner ⟨5916,by decide⟩) (atomSpan ⟨5916,by decide⟩) (atomLeft ⟨5916,by decide⟩) (atomRight ⟨5916,by decide⟩) := by
  have hs : atomSpan ⟨5916,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5916,by decide⟩ = (⟨29374416739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5916,by decide⟩ = (⟨5439783,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5916_0_0j0
  · exact n5916_0_0j1
  · exact n5916_0_0j2
  · exact n5916_0_0j3
  · exact n5916_0_0j4
  · exact n5916_0_0j5
  · exact n5916_0_0j6
  · exact n5916_0_0j7
  · exact n5916_0_0j8
  · exact n5916_0_0j9
  · exact n5916_0_0j10
private theorem n5917_0_0j0 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t0
private theorem n5917_0_0j1 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t1
private theorem n5917_0_0j2 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t2
private theorem n5917_0_0j3 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t3
private theorem n5917_0_0j5 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t5
private theorem n5917_0_0j6 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5917_0_0v (fun _ => activeSpan129) n5917_0_0t6
private theorem n5917_0_0j7 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t7
private theorem n5917_0_0j8 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t8
private theorem n5917_0_0j9 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5917_0_0v (by simp) n5917_0_0t9
private theorem n5917_0_0j4 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5917_valid endpointValue5918_valid endpointPass5917_4
private theorem n5917_0_0j10 : SpanFeatureComponent (atomOwner ⟨5917,by decide⟩) 129 (⟨5439783,8388608,by decide,by decide⟩ : ℚ) (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5917_valid endpointValue5918_valid endpointPass5917_10
theorem atomReplay5917 : Numerics.SpanFeatureBounds (atomOwner ⟨5917,by decide⟩) (atomSpan ⟨5917,by decide⟩) (atomLeft ⟨5917,by decide⟩) (atomRight ⟨5917,by decide⟩) := by
  have hs : atomSpan ⟨5917,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5917,by decide⟩ = (⟨5439783,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5917,by decide⟩ = (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5917_0_0j0
  · exact n5917_0_0j1
  · exact n5917_0_0j2
  · exact n5917_0_0j3
  · exact n5917_0_0j4
  · exact n5917_0_0j5
  · exact n5917_0_0j6
  · exact n5917_0_0j7
  · exact n5917_0_0j8
  · exact n5917_0_0j9
  · exact n5917_0_0j10
private theorem n5918_0_0j0 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t0
private theorem n5918_0_0j1 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t1
private theorem n5918_0_0j2 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t2
private theorem n5918_0_0j3 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t3
private theorem n5918_0_0j5 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t5
private theorem n5918_0_0j6 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5918_0_0v (fun _ => activeSpan129) n5918_0_0t6
private theorem n5918_0_0j7 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t7
private theorem n5918_0_0j8 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t8
private theorem n5918_0_0j9 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5918_0_0v (by simp) n5918_0_0t9
private theorem n5918_0_0j4 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5918_valid endpointValue5919_valid endpointPass5918_4
private theorem n5918_0_0j10 : SpanFeatureComponent (atomOwner ⟨5918,by decide⟩) 129 (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) (⟨11474863,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5918_valid endpointValue5919_valid endpointPass5918_10
theorem atomReplay5918 : Numerics.SpanFeatureBounds (atomOwner ⟨5918,by decide⟩) (atomSpan ⟨5918,by decide⟩) (atomLeft ⟨5918,by decide⟩) (atomRight ⟨5918,by decide⟩) := by
  have hs : atomSpan ⟨5918,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5918,by decide⟩ = (⟨29375239049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5918,by decide⟩ = (⟨11474863,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5918_0_0j0
  · exact n5918_0_0j1
  · exact n5918_0_0j2
  · exact n5918_0_0j3
  · exact n5918_0_0j4
  · exact n5918_0_0j5
  · exact n5918_0_0j6
  · exact n5918_0_0j7
  · exact n5918_0_0j8
  · exact n5918_0_0j9
  · exact n5918_0_0j10
private theorem n5919_0_0j0 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t0
private theorem n5919_0_0j1 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t1
private theorem n5919_0_0j2 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t2
private theorem n5919_0_0j3 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t3
private theorem n5919_0_0j5 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t5
private theorem n5919_0_0j6 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5919_0_0v (fun _ => activeSpan129) n5919_0_0t6
private theorem n5919_0_0j7 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t7
private theorem n5919_0_0j8 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t8
private theorem n5919_0_0j9 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5919_0_0v (by simp) n5919_0_0t9
private theorem n5919_0_0j4 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5919_valid endpointValue5920_valid endpointPass5919_4
private theorem n5919_0_0j10 : SpanFeatureComponent (atomOwner ⟨5919,by decide⟩) 129 (⟨11474863,17694720,by decide,by decide⟩ : ℚ) (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5919_valid endpointValue5920_valid endpointPass5919_10
theorem atomReplay5919 : Numerics.SpanFeatureBounds (atomOwner ⟨5919,by decide⟩) (atomSpan ⟨5919,by decide⟩) (atomLeft ⟨5919,by decide⟩) (atomRight ⟨5919,by decide⟩) := by
  have hs : atomSpan ⟨5919,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5919,by decide⟩ = (⟨11474863,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5919,by decide⟩ = (⟨1088002181,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5919_0_0j0
  · exact n5919_0_0j1
  · exact n5919_0_0j2
  · exact n5919_0_0j3
  · exact n5919_0_0j4
  · exact n5919_0_0j5
  · exact n5919_0_0j6
  · exact n5919_0_0j7
  · exact n5919_0_0j8
  · exact n5919_0_0j9
  · exact n5919_0_0j10

theorem replayPart184 : CoversIndices AtomReplayed 5888 5920 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5888 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5888
  · intro h
    exact atomReplay5889
  · intro h
    exact atomReplay5890
  · intro h
    exact atomReplay5891
  · intro h
    exact atomReplay5892
  · intro h
    exact atomReplay5893
  · intro h
    exact atomReplay5894
  · intro h
    exact atomReplay5895
  · intro h
    exact atomReplay5896
  · intro h
    exact atomReplay5897
  · intro h
    exact atomReplay5898
  · intro h
    exact atomReplay5899
  · intro h
    exact atomReplay5900
  · intro h
    exact atomReplay5901
  · intro h
    exact atomReplay5902
  · intro h
    exact atomReplay5903
  · intro h
    exact atomReplay5904
  · intro h
    exact atomReplay5905
  · intro h
    exact atomReplay5906
  · intro h
    exact atomReplay5907
  · intro h
    exact atomReplay5908
  · intro h
    exact atomReplay5909
  · intro h
    exact atomReplay5910
  · intro h
    exact atomReplay5911
  · intro h
    exact atomReplay5912
  · intro h
    exact atomReplay5913
  · intro h
    exact atomReplay5914
  · intro h
    exact atomReplay5915
  · intro h
    exact atomReplay5916
  · intro h
    exact atomReplay5917
  · intro h
    exact atomReplay5918
  · intro h
    exact atomReplay5919
end Frankl.CertificateFeature
