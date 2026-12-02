import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part040
import Frankl.CertificateFeatureReplay.Part038
import Frankl.CertificateActiveSets.Part028
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1280_0_0j0 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t0
private theorem n1280_0_0j1 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t1
private theorem n1280_0_0j2 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t2
private theorem n1280_0_0j3 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t3
private theorem n1280_0_0j5 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t5
private theorem n1280_0_0j6 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1280_0_0v (fun _ => activeSpan113) n1280_0_0t6
private theorem n1280_0_0j7 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t7
private theorem n1280_0_0j8 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t8
private theorem n1280_0_0j9 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t9
private theorem n1280_0_0j10 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1280_0_0v (by simp) n1280_0_0t10
private theorem n1280_0_0j4 : SpanFeatureComponent (atomOwner ⟨1280,by decide⟩) 113 (⟨233449,409600,by decide,by decide⟩ : ℚ) (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1280_valid endpointValue1281_valid endpointPass1280_4
theorem atomReplay1280 : Numerics.SpanFeatureBounds (atomOwner ⟨1280,by decide⟩) (atomSpan ⟨1280,by decide⟩) (atomLeft ⟨1280,by decide⟩) (atomRight ⟨1280,by decide⟩) := by
  have hs : atomSpan ⟨1280,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1280,by decide⟩ = (⟨233449,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1280,by decide⟩ = (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1280_0_0j0
  · exact n1280_0_0j1
  · exact n1280_0_0j2
  · exact n1280_0_0j3
  · exact n1280_0_0j4
  · exact n1280_0_0j5
  · exact n1280_0_0j6
  · exact n1280_0_0j7
  · exact n1280_0_0j8
  · exact n1280_0_0j9
  · exact n1280_0_0j10
private theorem n1281_0_0j0 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t0
private theorem n1281_0_0j1 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t1
private theorem n1281_0_0j2 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t2
private theorem n1281_0_0j3 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t3
private theorem n1281_0_0j5 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t5
private theorem n1281_0_0j6 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1281_0_0v (fun _ => activeSpan113) n1281_0_0t6
private theorem n1281_0_0j7 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t7
private theorem n1281_0_0j8 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t8
private theorem n1281_0_0j9 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t9
private theorem n1281_0_0j10 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1281_0_0v (by simp) n1281_0_0t10
private theorem n1281_0_0j4 : SpanFeatureComponent (atomOwner ⟨1281,by decide⟩) 113 (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1281_valid endpointValue1282_valid endpointPass1281_4
theorem atomReplay1281 : Numerics.SpanFeatureBounds (atomOwner ⟨1281,by decide⟩) (atomSpan ⟨1281,by decide⟩) (atomLeft ⟨1281,by decide⟩) (atomRight ⟨1281,by decide⟩) := by
  have hs : atomSpan ⟨1281,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1281,by decide⟩ = (⟨25817694479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1281,by decide⟩ = (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1281_0_0j0
  · exact n1281_0_0j1
  · exact n1281_0_0j2
  · exact n1281_0_0j3
  · exact n1281_0_0j4
  · exact n1281_0_0j5
  · exact n1281_0_0j6
  · exact n1281_0_0j7
  · exact n1281_0_0j8
  · exact n1281_0_0j9
  · exact n1281_0_0j10
private theorem n1282_0_0j0 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t0
private theorem n1282_0_0j1 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t1
private theorem n1282_0_0j2 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t2
private theorem n1282_0_0j3 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t3
private theorem n1282_0_0j5 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t5
private theorem n1282_0_0j6 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1282_0_0v (fun _ => activeSpan113) n1282_0_0t6
private theorem n1282_0_0j7 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t7
private theorem n1282_0_0j8 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t8
private theorem n1282_0_0j9 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t9
private theorem n1282_0_0j10 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1282_0_0v (by simp) n1282_0_0t10
private theorem n1282_0_0j4 : SpanFeatureComponent (atomOwner ⟨1282,by decide⟩) 113 (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1282_valid endpointValue1283_valid endpointPass1282_4
theorem atomReplay1282 : Numerics.SpanFeatureBounds (atomOwner ⟨1282,by decide⟩) (atomSpan ⟨1282,by decide⟩) (atomLeft ⟨1282,by decide⟩) (atomRight ⟨1282,by decide⟩) := by
  have hs : atomSpan ⟨1282,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1282,by decide⟩ = (⟨3227224391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1282,by decide⟩ = (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1282_0_0j0
  · exact n1282_0_0j1
  · exact n1282_0_0j2
  · exact n1282_0_0j3
  · exact n1282_0_0j4
  · exact n1282_0_0j5
  · exact n1282_0_0j6
  · exact n1282_0_0j7
  · exact n1282_0_0j8
  · exact n1282_0_0j9
  · exact n1282_0_0j10
private theorem n1283_0_0j0 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t0
private theorem n1283_0_0j1 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t1
private theorem n1283_0_0j2 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t2
private theorem n1283_0_0j3 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t3
private theorem n1283_0_0j5 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t5
private theorem n1283_0_0j6 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1283_0_0v (fun _ => activeSpan113) n1283_0_0t6
private theorem n1283_0_0j7 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t7
private theorem n1283_0_0j8 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t8
private theorem n1283_0_0j9 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t9
private theorem n1283_0_0j10 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1283_0_0v (by simp) n1283_0_0t10
private theorem n1283_0_0j4 : SpanFeatureComponent (atomOwner ⟨1283,by decide⟩) 113 (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) (⟨403406099,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1283_valid endpointValue1284_valid endpointPass1283_4
theorem atomReplay1283 : Numerics.SpanFeatureBounds (atomOwner ⟨1283,by decide⟩) (atomSpan ⟨1283,by decide⟩) (atomLeft ⟨1283,by decide⟩) (atomRight ⟨1283,by decide⟩) := by
  have hs : atomSpan ⟨1283,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1283,by decide⟩ = (⟨956218287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1283,by decide⟩ = (⟨403406099,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1283_0_0j0
  · exact n1283_0_0j1
  · exact n1283_0_0j2
  · exact n1283_0_0j3
  · exact n1283_0_0j4
  · exact n1283_0_0j5
  · exact n1283_0_0j6
  · exact n1283_0_0j7
  · exact n1283_0_0j8
  · exact n1283_0_0j9
  · exact n1283_0_0j10
private theorem n1284_0_0j0 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t0
private theorem n1284_0_0j1 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t1
private theorem n1284_0_0j2 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t2
private theorem n1284_0_0j3 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t3
private theorem n1284_0_0j5 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t5
private theorem n1284_0_0j6 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1284_0_0v (fun _ => activeSpan113) n1284_0_0t6
private theorem n1284_0_0j7 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t7
private theorem n1284_0_0j8 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t8
private theorem n1284_0_0j9 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t9
private theorem n1284_0_0j10 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1284_0_0v (by simp) n1284_0_0t10
private theorem n1284_0_0j4 : SpanFeatureComponent (atomOwner ⟨1284,by decide⟩) 113 (⟨403406099,707788800,by decide,by decide⟩ : ℚ) (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1284_valid endpointValue1285_valid endpointPass1284_4
theorem atomReplay1284 : Numerics.SpanFeatureBounds (atomOwner ⟨1284,by decide⟩) (atomSpan ⟨1284,by decide⟩) (atomLeft ⟨1284,by decide⟩) (atomRight ⟨1284,by decide⟩) := by
  have hs : atomSpan ⟨1284,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1284,by decide⟩ = (⟨403406099,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1284,by decide⟩ = (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1284_0_0j0
  · exact n1284_0_0j1
  · exact n1284_0_0j2
  · exact n1284_0_0j3
  · exact n1284_0_0j4
  · exact n1284_0_0j5
  · exact n1284_0_0j6
  · exact n1284_0_0j7
  · exact n1284_0_0j8
  · exact n1284_0_0j9
  · exact n1284_0_0j10
private theorem n1285_0_0j0 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t0
private theorem n1285_0_0j1 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t1
private theorem n1285_0_0j2 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t2
private theorem n1285_0_0j3 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t3
private theorem n1285_0_0j5 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t5
private theorem n1285_0_0j6 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1285_0_0v (fun _ => activeSpan113) n1285_0_0t6
private theorem n1285_0_0j7 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t7
private theorem n1285_0_0j8 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t8
private theorem n1285_0_0j9 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t9
private theorem n1285_0_0j10 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1285_0_0v (by simp) n1285_0_0t10
private theorem n1285_0_0j4 : SpanFeatureComponent (atomOwner ⟨1285,by decide⟩) 113 (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) (⟨119528599,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1285_valid endpointValue1286_valid endpointPass1285_4
theorem atomReplay1285 : Numerics.SpanFeatureBounds (atomOwner ⟨1285,by decide⟩) (atomSpan ⟨1285,by decide⟩) (atomLeft ⟨1285,by decide⟩) (atomRight ⟨1285,by decide⟩) := by
  have hs : atomSpan ⟨1285,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1285,by decide⟩ = (⟨25818084883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1285,by decide⟩ = (⟨119528599,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1285_0_0j0
  · exact n1285_0_0j1
  · exact n1285_0_0j2
  · exact n1285_0_0j3
  · exact n1285_0_0j4
  · exact n1285_0_0j5
  · exact n1285_0_0j6
  · exact n1285_0_0j7
  · exact n1285_0_0j8
  · exact n1285_0_0j9
  · exact n1285_0_0j10
private theorem n1286_0_0j0 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t0
private theorem n1286_0_0j1 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t1
private theorem n1286_0_0j2 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t2
private theorem n1286_0_0j3 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t3
private theorem n1286_0_0j5 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t5
private theorem n1286_0_0j6 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1286_0_0v (fun _ => activeSpan113) n1286_0_0t6
private theorem n1286_0_0j7 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t7
private theorem n1286_0_0j8 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t8
private theorem n1286_0_0j9 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t9
private theorem n1286_0_0j10 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1286_0_0v (by simp) n1286_0_0t10
private theorem n1286_0_0j4 : SpanFeatureComponent (atomOwner ⟨1286,by decide⟩) 113 (⟨119528599,209715200,by decide,by decide⟩ : ℚ) (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1286_valid endpointValue1287_valid endpointPass1286_4
theorem atomReplay1286 : Numerics.SpanFeatureBounds (atomOwner ⟨1286,by decide⟩) (atomSpan ⟨1286,by decide⟩) (atomLeft ⟨1286,by decide⟩) (atomRight ⟨1286,by decide⟩) := by
  have hs : atomSpan ⟨1286,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1286,by decide⟩ = (⟨119528599,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1286,by decide⟩ = (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1286_0_0j0
  · exact n1286_0_0j1
  · exact n1286_0_0j2
  · exact n1286_0_0j3
  · exact n1286_0_0j4
  · exact n1286_0_0j5
  · exact n1286_0_0j6
  · exact n1286_0_0j7
  · exact n1286_0_0j8
  · exact n1286_0_0j9
  · exact n1286_0_0j10
private theorem n1287_0_0j0 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t0
private theorem n1287_0_0j1 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t1
private theorem n1287_0_0j2 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t2
private theorem n1287_0_0j3 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t3
private theorem n1287_0_0j5 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t5
private theorem n1287_0_0j6 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1287_0_0v (fun _ => activeSpan113) n1287_0_0t6
private theorem n1287_0_0j7 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t7
private theorem n1287_0_0j8 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t8
private theorem n1287_0_0j9 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t9
private theorem n1287_0_0j10 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1287_0_0v (by simp) n1287_0_0t10
private theorem n1287_0_0j4 : SpanFeatureComponent (atomOwner ⟨1287,by decide⟩) 113 (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) (⟨50426477,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1287_valid endpointValue1288_valid endpointPass1287_4
theorem atomReplay1287 : Numerics.SpanFeatureBounds (atomOwner ⟨1287,by decide⟩) (atomSpan ⟨1287,by decide⟩) (atomLeft ⟨1287,by decide⟩) (atomRight ⟨1287,by decide⟩) := by
  have hs : atomSpan ⟨1287,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1287,by decide⟩ = (⟨25818267833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1287,by decide⟩ = (⟨50426477,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1287_0_0j0
  · exact n1287_0_0j1
  · exact n1287_0_0j2
  · exact n1287_0_0j3
  · exact n1287_0_0j4
  · exact n1287_0_0j5
  · exact n1287_0_0j6
  · exact n1287_0_0j7
  · exact n1287_0_0j8
  · exact n1287_0_0j9
  · exact n1287_0_0j10
private theorem n1288_0_0j0 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t0
private theorem n1288_0_0j1 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t1
private theorem n1288_0_0j2 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t2
private theorem n1288_0_0j3 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t3
private theorem n1288_0_0j5 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t5
private theorem n1288_0_0j6 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1288_0_0v (fun _ => activeSpan113) n1288_0_0t6
private theorem n1288_0_0j7 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t7
private theorem n1288_0_0j8 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t8
private theorem n1288_0_0j9 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t9
private theorem n1288_0_0j10 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1288_0_0v (by simp) n1288_0_0t10
private theorem n1288_0_0j4 : SpanFeatureComponent (atomOwner ⟨1288,by decide⟩) 113 (⟨50426477,88473600,by decide,by decide⟩ : ℚ) (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1288_valid endpointValue1289_valid endpointPass1288_4
theorem atomReplay1288 : Numerics.SpanFeatureBounds (atomOwner ⟨1288,by decide⟩) (atomSpan ⟨1288,by decide⟩) (atomLeft ⟨1288,by decide⟩) (atomRight ⟨1288,by decide⟩) := by
  have hs : atomSpan ⟨1288,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1288,by decide⟩ = (⟨50426477,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1288,by decide⟩ = (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1288_0_0j0
  · exact n1288_0_0j1
  · exact n1288_0_0j2
  · exact n1288_0_0j3
  · exact n1288_0_0j4
  · exact n1288_0_0j5
  · exact n1288_0_0j6
  · exact n1288_0_0j7
  · exact n1288_0_0j8
  · exact n1288_0_0j9
  · exact n1288_0_0j10
private theorem n1289_0_0j0 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t0
private theorem n1289_0_0j1 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t1
private theorem n1289_0_0j2 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t2
private theorem n1289_0_0j3 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t3
private theorem n1289_0_0j5 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t5
private theorem n1289_0_0j6 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1289_0_0v (fun _ => activeSpan113) n1289_0_0t6
private theorem n1289_0_0j7 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t7
private theorem n1289_0_0j8 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t8
private theorem n1289_0_0j9 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t9
private theorem n1289_0_0j10 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1289_0_0v (by simp) n1289_0_0t10
private theorem n1289_0_0j4 : SpanFeatureComponent (atomOwner ⟨1289,by decide⟩) 113 (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1289_valid endpointValue1290_valid endpointPass1289_4
theorem atomReplay1289 : Numerics.SpanFeatureBounds (atomOwner ⟨1289,by decide⟩) (atomSpan ⟨1289,by decide⟩) (atomLeft ⟨1289,by decide⟩) (atomRight ⟨1289,by decide⟩) := by
  have hs : atomSpan ⟨1289,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1289,by decide⟩ = (⟨956238613,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1289,by decide⟩ = (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1289_0_0j0
  · exact n1289_0_0j1
  · exact n1289_0_0j2
  · exact n1289_0_0j3
  · exact n1289_0_0j4
  · exact n1289_0_0j5
  · exact n1289_0_0j6
  · exact n1289_0_0j7
  · exact n1289_0_0j8
  · exact n1289_0_0j9
  · exact n1289_0_0j10
private theorem n1290_0_0j0 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t0
private theorem n1290_0_0j1 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t1
private theorem n1290_0_0j2 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t2
private theorem n1290_0_0j3 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t3
private theorem n1290_0_0j5 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t5
private theorem n1290_0_0j6 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1290_0_0v (fun _ => activeSpan113) n1290_0_0t6
private theorem n1290_0_0j7 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t7
private theorem n1290_0_0j8 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t8
private theorem n1290_0_0j9 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t9
private theorem n1290_0_0j10 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1290_0_0v (by simp) n1290_0_0t10
private theorem n1290_0_0j4 : SpanFeatureComponent (atomOwner ⟨1290,by decide⟩) 113 (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1290_valid endpointValue1291_valid endpointPass1290_4
theorem atomReplay1290 : Numerics.SpanFeatureBounds (atomOwner ⟨1290,by decide⟩) (atomSpan ⟨1290,by decide⟩) (atomLeft ⟨1290,by decide⟩) (atomRight ⟨1290,by decide⟩) := by
  have hs : atomSpan ⟨1290,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1290,by decide⟩ = (⟨3227315851,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1290,by decide⟩ = (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1290_0_0j0
  · exact n1290_0_0j1
  · exact n1290_0_0j2
  · exact n1290_0_0j3
  · exact n1290_0_0j4
  · exact n1290_0_0j5
  · exact n1290_0_0j6
  · exact n1290_0_0j7
  · exact n1290_0_0j8
  · exact n1290_0_0j9
  · exact n1290_0_0j10
private theorem n1291_0_0j0 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t0
private theorem n1291_0_0j1 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t1
private theorem n1291_0_0j2 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t2
private theorem n1291_0_0j3 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t3
private theorem n1291_0_0j5 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t5
private theorem n1291_0_0j6 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1291_0_0v (fun _ => activeSpan113) n1291_0_0t6
private theorem n1291_0_0j7 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t7
private theorem n1291_0_0j8 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t8
private theorem n1291_0_0j9 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t9
private theorem n1291_0_0j10 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1291_0_0v (by simp) n1291_0_0t10
private theorem n1291_0_0j4 : SpanFeatureComponent (atomOwner ⟨1291,by decide⟩) 113 (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) (⟨14941371,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1291_valid endpointValue1292_valid endpointPass1291_4
theorem atomReplay1291 : Numerics.SpanFeatureBounds (atomOwner ⟨1291,by decide⟩) (atomSpan ⟨1291,by decide⟩) (atomLeft ⟨1291,by decide⟩) (atomRight ⟨1291,by decide⟩) := by
  have hs : atomSpan ⟨1291,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1291,by decide⟩ = (⟨25818608989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1291,by decide⟩ = (⟨14941371,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1291_0_0j0
  · exact n1291_0_0j1
  · exact n1291_0_0j2
  · exact n1291_0_0j3
  · exact n1291_0_0j4
  · exact n1291_0_0j5
  · exact n1291_0_0j6
  · exact n1291_0_0j7
  · exact n1291_0_0j8
  · exact n1291_0_0j9
  · exact n1291_0_0j10
private theorem n1292_0_0j0 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t0
private theorem n1292_0_0j1 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t1
private theorem n1292_0_0j2 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t2
private theorem n1292_0_0j3 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t3
private theorem n1292_0_0j5 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t5
private theorem n1292_0_0j6 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1292_0_0v (fun _ => activeSpan113) n1292_0_0t6
private theorem n1292_0_0j7 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t7
private theorem n1292_0_0j8 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t8
private theorem n1292_0_0j9 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t9
private theorem n1292_0_0j10 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1292_0_0v (by simp) n1292_0_0t10
private theorem n1292_0_0j4 : SpanFeatureComponent (atomOwner ⟨1292,by decide⟩) 113 (⟨14941371,26214400,by decide,by decide⟩ : ℚ) (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1292_valid endpointValue1293_valid endpointPass1292_4
theorem atomReplay1292 : Numerics.SpanFeatureBounds (atomOwner ⟨1292,by decide⟩) (atomSpan ⟨1292,by decide⟩) (atomLeft ⟨1292,by decide⟩) (atomRight ⟨1292,by decide⟩) := by
  have hs : atomSpan ⟨1292,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1292,by decide⟩ = (⟨14941371,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1292,by decide⟩ = (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1292_0_0j0
  · exact n1292_0_0j1
  · exact n1292_0_0j2
  · exact n1292_0_0j3
  · exact n1292_0_0j4
  · exact n1292_0_0j5
  · exact n1292_0_0j6
  · exact n1292_0_0j7
  · exact n1292_0_0j8
  · exact n1292_0_0j9
  · exact n1292_0_0j10
private theorem n1293_0_0j0 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t0
private theorem n1293_0_0j1 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t1
private theorem n1293_0_0j2 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t2
private theorem n1293_0_0j3 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t3
private theorem n1293_0_0j5 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t5
private theorem n1293_0_0j6 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1293_0_0v (fun _ => activeSpan113) n1293_0_0t6
private theorem n1293_0_0j7 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t7
private theorem n1293_0_0j8 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t8
private theorem n1293_0_0j9 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t9
private theorem n1293_0_0j10 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1293_0_0v (by simp) n1293_0_0t10
private theorem n1293_0_0j4 : SpanFeatureComponent (atomOwner ⟨1293,by decide⟩) 113 (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1293_valid endpointValue1294_valid endpointPass1293_4
theorem atomReplay1293 : Numerics.SpanFeatureBounds (atomOwner ⟨1293,by decide⟩) (atomSpan ⟨1293,by decide⟩) (atomLeft ⟨1293,by decide⟩) (atomRight ⟨1293,by decide⟩) := by
  have hs : atomSpan ⟨1293,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1293,by decide⟩ = (⟨25818767099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1293,by decide⟩ = (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1293_0_0j0
  · exact n1293_0_0j1
  · exact n1293_0_0j2
  · exact n1293_0_0j3
  · exact n1293_0_0j4
  · exact n1293_0_0j5
  · exact n1293_0_0j6
  · exact n1293_0_0j7
  · exact n1293_0_0j8
  · exact n1293_0_0j9
  · exact n1293_0_0j10
private theorem n1294_0_0j0 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t0
private theorem n1294_0_0j1 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t1
private theorem n1294_0_0j2 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t2
private theorem n1294_0_0j3 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t3
private theorem n1294_0_0j5 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t5
private theorem n1294_0_0j6 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1294_0_0v (fun _ => activeSpan113) n1294_0_0t6
private theorem n1294_0_0j7 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t7
private theorem n1294_0_0j8 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t8
private theorem n1294_0_0j9 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t9
private theorem n1294_0_0j10 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1294_0_0v (by simp) n1294_0_0t10
private theorem n1294_0_0j4 : SpanFeatureComponent (atomOwner ⟨1294,by decide⟩) 113 (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1294_valid endpointValue1295_valid endpointPass1294_4
theorem atomReplay1294 : Numerics.SpanFeatureBounds (atomOwner ⟨1294,by decide⟩) (atomSpan ⟨1294,by decide⟩) (atomLeft ⟨1294,by decide⟩) (atomRight ⟨1294,by decide⟩) := by
  have hs : atomSpan ⟨1294,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1294,by decide⟩ = (⟨3227355377,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1294,by decide⟩ = (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1294_0_0j0
  · exact n1294_0_0j1
  · exact n1294_0_0j2
  · exact n1294_0_0j3
  · exact n1294_0_0j4
  · exact n1294_0_0j5
  · exact n1294_0_0j6
  · exact n1294_0_0j7
  · exact n1294_0_0j8
  · exact n1294_0_0j9
  · exact n1294_0_0j10
private theorem n1295_0_0j0 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t0
private theorem n1295_0_0j1 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t1
private theorem n1295_0_0j2 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t2
private theorem n1295_0_0j3 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t3
private theorem n1295_0_0j5 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t5
private theorem n1295_0_0j6 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1295_0_0v (fun _ => activeSpan113) n1295_0_0t6
private theorem n1295_0_0j7 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t7
private theorem n1295_0_0j8 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t8
private theorem n1295_0_0j9 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t9
private theorem n1295_0_0j10 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1295_0_0v (by simp) n1295_0_0t10
private theorem n1295_0_0j4 : SpanFeatureComponent (atomOwner ⟨1295,by decide⟩) 113 (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) (⟨787933,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1295_valid endpointValue1296_valid endpointPass1295_4
theorem atomReplay1295 : Numerics.SpanFeatureBounds (atomOwner ⟨1295,by decide⟩) (atomSpan ⟨1295,by decide⟩) (atomLeft ⟨1295,by decide⟩) (atomRight ⟨1295,by decide⟩) := by
  have hs : atomSpan ⟨1295,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1295,by decide⟩ = (⟨956256179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1295,by decide⟩ = (⟨787933,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1295_0_0j0
  · exact n1295_0_0j1
  · exact n1295_0_0j2
  · exact n1295_0_0j3
  · exact n1295_0_0j4
  · exact n1295_0_0j5
  · exact n1295_0_0j6
  · exact n1295_0_0j7
  · exact n1295_0_0j8
  · exact n1295_0_0j9
  · exact n1295_0_0j10
private theorem n1296_0_0j0 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t0
private theorem n1296_0_0j1 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t1
private theorem n1296_0_0j2 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t2
private theorem n1296_0_0j3 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t3
private theorem n1296_0_0j5 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t5
private theorem n1296_0_0j6 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1296_0_0v (fun _ => activeSpan113) n1296_0_0t6
private theorem n1296_0_0j7 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t7
private theorem n1296_0_0j8 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t8
private theorem n1296_0_0j9 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t9
private theorem n1296_0_0j10 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1296_0_0v (by simp) n1296_0_0t10
private theorem n1296_0_0j4 : SpanFeatureComponent (atomOwner ⟨1296,by decide⟩) 113 (⟨787933,1382400,by decide,by decide⟩ : ℚ) (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1296_valid endpointValue1297_valid endpointPass1296_4
theorem atomReplay1296 : Numerics.SpanFeatureBounds (atomOwner ⟨1296,by decide⟩) (atomSpan ⟨1296,by decide⟩) (atomLeft ⟨1296,by decide⟩) (atomRight ⟨1296,by decide⟩) := by
  have hs : atomSpan ⟨1296,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1296,by decide⟩ = (⟨787933,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1296,by decide⟩ = (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1296_0_0j0
  · exact n1296_0_0j1
  · exact n1296_0_0j2
  · exact n1296_0_0j3
  · exact n1296_0_0j4
  · exact n1296_0_0j5
  · exact n1296_0_0j6
  · exact n1296_0_0j7
  · exact n1296_0_0j8
  · exact n1296_0_0j9
  · exact n1296_0_0j10
private theorem n1297_0_0j0 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t0
private theorem n1297_0_0j1 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t1
private theorem n1297_0_0j2 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t2
private theorem n1297_0_0j3 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t3
private theorem n1297_0_0j5 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t5
private theorem n1297_0_0j6 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1297_0_0v (fun _ => activeSpan113) n1297_0_0t6
private theorem n1297_0_0j7 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t7
private theorem n1297_0_0j8 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t8
private theorem n1297_0_0j9 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t9
private theorem n1297_0_0j10 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1297_0_0v (by simp) n1297_0_0t10
private theorem n1297_0_0j4 : SpanFeatureComponent (atomOwner ⟨1297,by decide⟩) 113 (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) (⟨119532989,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1297_valid endpointValue1298_valid endpointPass1297_4
theorem atomReplay1297 : Numerics.SpanFeatureBounds (atomOwner ⟨1297,by decide⟩) (atomSpan ⟨1297,by decide⟩) (atomLeft ⟨1297,by decide⟩) (atomRight ⟨1297,by decide⟩) := by
  have hs : atomSpan ⟨1297,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1297,by decide⟩ = (⟨25819058143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1297,by decide⟩ = (⟨119532989,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1297_0_0j0
  · exact n1297_0_0j1
  · exact n1297_0_0j2
  · exact n1297_0_0j3
  · exact n1297_0_0j4
  · exact n1297_0_0j5
  · exact n1297_0_0j6
  · exact n1297_0_0j7
  · exact n1297_0_0j8
  · exact n1297_0_0j9
  · exact n1297_0_0j10
private theorem n1298_0_0j0 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t0
private theorem n1298_0_0j1 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t1
private theorem n1298_0_0j2 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t2
private theorem n1298_0_0j3 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t3
private theorem n1298_0_0j5 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t5
private theorem n1298_0_0j6 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1298_0_0v (fun _ => activeSpan113) n1298_0_0t6
private theorem n1298_0_0j7 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t7
private theorem n1298_0_0j8 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t8
private theorem n1298_0_0j9 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t9
private theorem n1298_0_0j10 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1298_0_0v (by simp) n1298_0_0t10
private theorem n1298_0_0j4 : SpanFeatureComponent (atomOwner ⟨1298,by decide⟩) 113 (⟨119532989,209715200,by decide,by decide⟩ : ℚ) (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1298_valid endpointValue1299_valid endpointPass1298_4
theorem atomReplay1298 : Numerics.SpanFeatureBounds (atomOwner ⟨1298,by decide⟩) (atomSpan ⟨1298,by decide⟩) (atomLeft ⟨1298,by decide⟩) (atomRight ⟨1298,by decide⟩) := by
  have hs : atomSpan ⟨1298,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1298,by decide⟩ = (⟨119532989,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1298,by decide⟩ = (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1298_0_0j0
  · exact n1298_0_0j1
  · exact n1298_0_0j2
  · exact n1298_0_0j3
  · exact n1298_0_0j4
  · exact n1298_0_0j5
  · exact n1298_0_0j6
  · exact n1298_0_0j7
  · exact n1298_0_0j8
  · exact n1298_0_0j9
  · exact n1298_0_0j10
private theorem n1299_0_0j0 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t0
private theorem n1299_0_0j1 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t1
private theorem n1299_0_0j2 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t2
private theorem n1299_0_0j3 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t3
private theorem n1299_0_0j5 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t5
private theorem n1299_0_0j6 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1299_0_0v (fun _ => activeSpan113) n1299_0_0t6
private theorem n1299_0_0j7 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t7
private theorem n1299_0_0j8 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t8
private theorem n1299_0_0j9 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t9
private theorem n1299_0_0j10 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1299_0_0v (by simp) n1299_0_0t10
private theorem n1299_0_0j4 : SpanFeatureComponent (atomOwner ⟨1299,by decide⟩) 113 (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) (⟨403425847,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1299_valid endpointValue1300_valid endpointPass1299_4
theorem atomReplay1299 : Numerics.SpanFeatureBounds (atomOwner ⟨1299,by decide⟩) (atomSpan ⟨1299,by decide⟩) (atomLeft ⟨1299,by decide⟩) (atomRight ⟨1299,by decide⟩) := by
  have hs : atomSpan ⟨1299,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1299,by decide⟩ = (⟨25819190981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1299,by decide⟩ = (⟨403425847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1299_0_0j0
  · exact n1299_0_0j1
  · exact n1299_0_0j2
  · exact n1299_0_0j3
  · exact n1299_0_0j4
  · exact n1299_0_0j5
  · exact n1299_0_0j6
  · exact n1299_0_0j7
  · exact n1299_0_0j8
  · exact n1299_0_0j9
  · exact n1299_0_0j10
private theorem n1300_0_0j0 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t0
private theorem n1300_0_0j1 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t1
private theorem n1300_0_0j2 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t2
private theorem n1300_0_0j3 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t3
private theorem n1300_0_0j5 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t5
private theorem n1300_0_0j6 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1300_0_0v (fun _ => activeSpan113) n1300_0_0t6
private theorem n1300_0_0j7 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t7
private theorem n1300_0_0j8 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t8
private theorem n1300_0_0j9 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t9
private theorem n1300_0_0j10 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1300_0_0v (by simp) n1300_0_0t10
private theorem n1300_0_0j4 : SpanFeatureComponent (atomOwner ⟨1300,by decide⟩) 113 (⟨403425847,707788800,by decide,by decide⟩ : ℚ) (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1300_valid endpointValue1301_valid endpointPass1300_4
theorem atomReplay1300 : Numerics.SpanFeatureBounds (atomOwner ⟨1300,by decide⟩) (atomSpan ⟨1300,by decide⟩) (atomLeft ⟨1300,by decide⟩) (atomRight ⟨1300,by decide⟩) := by
  have hs : atomSpan ⟨1300,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1300,by decide⟩ = (⟨403425847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1300,by decide⟩ = (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1300_0_0j0
  · exact n1300_0_0j1
  · exact n1300_0_0j2
  · exact n1300_0_0j3
  · exact n1300_0_0j4
  · exact n1300_0_0j5
  · exact n1300_0_0j6
  · exact n1300_0_0j7
  · exact n1300_0_0j8
  · exact n1300_0_0j9
  · exact n1300_0_0j10
private theorem n1301_0_0j0 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t0
private theorem n1301_0_0j1 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t1
private theorem n1301_0_0j2 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t2
private theorem n1301_0_0j3 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t3
private theorem n1301_0_0j5 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t5
private theorem n1301_0_0j6 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1301_0_0v (fun _ => activeSpan113) n1301_0_0t6
private theorem n1301_0_0j7 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t7
private theorem n1301_0_0j8 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t8
private theorem n1301_0_0j9 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t9
private theorem n1301_0_0j10 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1301_0_0v (by simp) n1301_0_0t10
private theorem n1301_0_0j4 : SpanFeatureComponent (atomOwner ⟨1301,by decide⟩) 113 (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1301_valid endpointValue1302_valid endpointPass1301_4
theorem atomReplay1301 : Numerics.SpanFeatureBounds (atomOwner ⟨1301,by decide⟩) (atomSpan ⟨1301,by decide⟩) (atomLeft ⟨1301,by decide⟩) (atomRight ⟨1301,by decide⟩) := by
  have hs : atomSpan ⟨1301,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1301,by decide⟩ = (⟨956270937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1301,by decide⟩ = (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1301_0_0j0
  · exact n1301_0_0j1
  · exact n1301_0_0j2
  · exact n1301_0_0j3
  · exact n1301_0_0j4
  · exact n1301_0_0j5
  · exact n1301_0_0j6
  · exact n1301_0_0j7
  · exact n1301_0_0j8
  · exact n1301_0_0j9
  · exact n1301_0_0j10
private theorem n1302_0_0j0 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t0
private theorem n1302_0_0j1 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t1
private theorem n1302_0_0j2 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t2
private theorem n1302_0_0j3 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t3
private theorem n1302_0_0j5 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t5
private theorem n1302_0_0j6 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1302_0_0v (fun _ => activeSpan113) n1302_0_0t6
private theorem n1302_0_0j7 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t7
private theorem n1302_0_0j8 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t8
private theorem n1302_0_0j9 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t9
private theorem n1302_0_0j10 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1302_0_0v (by simp) n1302_0_0t10
private theorem n1302_0_0j4 : SpanFeatureComponent (atomOwner ⟨1302,by decide⟩) 113 (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1302_valid endpointValue1303_valid endpointPass1302_4
theorem atomReplay1302 : Numerics.SpanFeatureBounds (atomOwner ⟨1302,by decide⟩) (atomSpan ⟨1302,by decide⟩) (atomLeft ⟨1302,by decide⟩) (atomRight ⟨1302,by decide⟩) := by
  have hs : atomSpan ⟨1302,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1302,by decide⟩ = (⟨3227421781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1302,by decide⟩ = (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1302_0_0j0
  · exact n1302_0_0j1
  · exact n1302_0_0j2
  · exact n1302_0_0j3
  · exact n1302_0_0j4
  · exact n1302_0_0j5
  · exact n1302_0_0j6
  · exact n1302_0_0j7
  · exact n1302_0_0j8
  · exact n1302_0_0j9
  · exact n1302_0_0j10
private theorem n1303_0_0j0 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t0
private theorem n1303_0_0j1 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t1
private theorem n1303_0_0j2 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t2
private theorem n1303_0_0j3 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t3
private theorem n1303_0_0j5 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t5
private theorem n1303_0_0j6 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1303_0_0v (fun _ => activeSpan113) n1303_0_0t6
private theorem n1303_0_0j7 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t7
private theorem n1303_0_0j8 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t8
private theorem n1303_0_0j9 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t9
private theorem n1303_0_0j10 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1303_0_0v (by simp) n1303_0_0t10
private theorem n1303_0_0j4 : SpanFeatureComponent (atomOwner ⟨1303,by decide⟩) 113 (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) (⟨1867729,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1303_valid endpointValue1304_valid endpointPass1303_4
theorem atomReplay1303 : Numerics.SpanFeatureBounds (atomOwner ⟨1303,by decide⟩) (atomSpan ⟨1303,by decide⟩) (atomLeft ⟨1303,by decide⟩) (atomRight ⟨1303,by decide⟩) := by
  have hs : atomSpan ⟨1303,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1303,by decide⟩ = (⟨25819431049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1303,by decide⟩ = (⟨1867729,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1303_0_0j0
  · exact n1303_0_0j1
  · exact n1303_0_0j2
  · exact n1303_0_0j3
  · exact n1303_0_0j4
  · exact n1303_0_0j5
  · exact n1303_0_0j6
  · exact n1303_0_0j7
  · exact n1303_0_0j8
  · exact n1303_0_0j9
  · exact n1303_0_0j10
private theorem n1304_0_0j0 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t0
private theorem n1304_0_0j1 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t1
private theorem n1304_0_0j2 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t2
private theorem n1304_0_0j3 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t3
private theorem n1304_0_0j5 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t5
private theorem n1304_0_0j6 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1304_0_0v (fun _ => activeSpan113) n1304_0_0t6
private theorem n1304_0_0j7 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t7
private theorem n1304_0_0j8 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t8
private theorem n1304_0_0j9 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t9
private theorem n1304_0_0j10 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1304_0_0v (by simp) n1304_0_0t10
private theorem n1304_0_0j4 : SpanFeatureComponent (atomOwner ⟨1304,by decide⟩) 113 (⟨1867729,3276800,by decide,by decide⟩ : ℚ) (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1304_valid endpointValue1305_valid endpointPass1304_4
theorem atomReplay1304 : Numerics.SpanFeatureBounds (atomOwner ⟨1304,by decide⟩) (atomSpan ⟨1304,by decide⟩) (atomLeft ⟨1304,by decide⟩) (atomRight ⟨1304,by decide⟩) := by
  have hs : atomSpan ⟨1304,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1304,by decide⟩ = (⟨1867729,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1304,by decide⟩ = (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1304_0_0j0
  · exact n1304_0_0j1
  · exact n1304_0_0j2
  · exact n1304_0_0j3
  · exact n1304_0_0j4
  · exact n1304_0_0j5
  · exact n1304_0_0j6
  · exact n1304_0_0j7
  · exact n1304_0_0j8
  · exact n1304_0_0j9
  · exact n1304_0_0j10
private theorem n1305_0_0j0 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t0
private theorem n1305_0_0j1 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t1
private theorem n1305_0_0j2 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t2
private theorem n1305_0_0j3 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t3
private theorem n1305_0_0j5 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t5
private theorem n1305_0_0j6 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1305_0_0v (fun _ => activeSpan113) n1305_0_0t6
private theorem n1305_0_0j7 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t7
private theorem n1305_0_0j8 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t8
private theorem n1305_0_0j9 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t9
private theorem n1305_0_0j10 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1305_0_0v (by simp) n1305_0_0t10
private theorem n1305_0_0j4 : SpanFeatureComponent (atomOwner ⟨1305,by decide⟩) 113 (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1305_valid endpointValue1306_valid endpointPass1305_4
theorem atomReplay1305 : Numerics.SpanFeatureBounds (atomOwner ⟨1305,by decide⟩) (atomSpan ⟨1305,by decide⟩) (atomLeft ⟨1305,by decide⟩) (atomRight ⟨1305,by decide⟩) := by
  have hs : atomSpan ⟨1305,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1305,by decide⟩ = (⟨25819538183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1305,by decide⟩ = (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1305_0_0j0
  · exact n1305_0_0j1
  · exact n1305_0_0j2
  · exact n1305_0_0j3
  · exact n1305_0_0j4
  · exact n1305_0_0j5
  · exact n1305_0_0j6
  · exact n1305_0_0j7
  · exact n1305_0_0j8
  · exact n1305_0_0j9
  · exact n1305_0_0j10
private theorem n1306_0_0j0 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t0
private theorem n1306_0_0j1 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t1
private theorem n1306_0_0j2 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t2
private theorem n1306_0_0j3 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t3
private theorem n1306_0_0j5 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t5
private theorem n1306_0_0j6 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1306_0_0v (fun _ => activeSpan113) n1306_0_0t6
private theorem n1306_0_0j7 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t7
private theorem n1306_0_0j8 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t8
private theorem n1306_0_0j9 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t9
private theorem n1306_0_0j10 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1306_0_0v (by simp) n1306_0_0t10
private theorem n1306_0_0j4 : SpanFeatureComponent (atomOwner ⟨1306,by decide⟩) 113 (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1306_valid endpointValue1307_valid endpointPass1306_4
theorem atomReplay1306 : Numerics.SpanFeatureBounds (atomOwner ⟨1306,by decide⟩) (atomSpan ⟨1306,by decide⟩) (atomLeft ⟨1306,by decide⟩) (atomRight ⟨1306,by decide⟩) := by
  have hs : atomSpan ⟨1306,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1306,by decide⟩ = (⟨3227448563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1306,by decide⟩ = (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1306_0_0j0
  · exact n1306_0_0j1
  · exact n1306_0_0j2
  · exact n1306_0_0j3
  · exact n1306_0_0j4
  · exact n1306_0_0j5
  · exact n1306_0_0j6
  · exact n1306_0_0j7
  · exact n1306_0_0j8
  · exact n1306_0_0j9
  · exact n1306_0_0j10
private theorem n1307_0_0j0 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t0
private theorem n1307_0_0j1 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t1
private theorem n1307_0_0j2 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t2
private theorem n1307_0_0j3 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t3
private theorem n1307_0_0j5 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t5
private theorem n1307_0_0j6 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1307_0_0v (fun _ => activeSpan113) n1307_0_0t6
private theorem n1307_0_0j7 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t7
private theorem n1307_0_0j8 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t8
private theorem n1307_0_0j9 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t9
private theorem n1307_0_0j10 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1307_0_0v (by simp) n1307_0_0t10
private theorem n1307_0_0j4 : SpanFeatureComponent (atomOwner ⟨1307,by decide⟩) 113 (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) (⟨403432541,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1307_valid endpointValue1308_valid endpointPass1307_4
theorem atomReplay1307 : Numerics.SpanFeatureBounds (atomOwner ⟨1307,by decide⟩) (atomSpan ⟨1307,by decide⟩) (atomLeft ⟨1307,by decide⟩) (atomRight ⟨1307,by decide⟩) := by
  have hs : atomSpan ⟨1307,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1307,by decide⟩ = (⟨956282839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1307,by decide⟩ = (⟨403432541,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1307_0_0j0
  · exact n1307_0_0j1
  · exact n1307_0_0j2
  · exact n1307_0_0j3
  · exact n1307_0_0j4
  · exact n1307_0_0j5
  · exact n1307_0_0j6
  · exact n1307_0_0j7
  · exact n1307_0_0j8
  · exact n1307_0_0j9
  · exact n1307_0_0j10
private theorem n1308_0_0j0 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t0
private theorem n1308_0_0j1 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t1
private theorem n1308_0_0j2 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t2
private theorem n1308_0_0j3 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t3
private theorem n1308_0_0j5 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t5
private theorem n1308_0_0j6 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1308_0_0v (fun _ => activeSpan113) n1308_0_0t6
private theorem n1308_0_0j7 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t7
private theorem n1308_0_0j8 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t8
private theorem n1308_0_0j9 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t9
private theorem n1308_0_0j10 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1308_0_0v (by simp) n1308_0_0t10
private theorem n1308_0_0j4 : SpanFeatureComponent (atomOwner ⟨1308,by decide⟩) 113 (⟨403432541,707788800,by decide,by decide⟩ : ℚ) (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1308_valid endpointValue1309_valid endpointPass1308_4
theorem atomReplay1308 : Numerics.SpanFeatureBounds (atomOwner ⟨1308,by decide⟩) (atomSpan ⟨1308,by decide⟩) (atomLeft ⟨1308,by decide⟩) (atomRight ⟨1308,by decide⟩) := by
  have hs : atomSpan ⟨1308,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1308,by decide⟩ = (⟨403432541,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1308,by decide⟩ = (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1308_0_0j0
  · exact n1308_0_0j1
  · exact n1308_0_0j2
  · exact n1308_0_0j3
  · exact n1308_0_0j4
  · exact n1308_0_0j5
  · exact n1308_0_0j6
  · exact n1308_0_0j7
  · exact n1308_0_0j8
  · exact n1308_0_0j9
  · exact n1308_0_0j10
private theorem n1309_0_0j0 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t0
private theorem n1309_0_0j1 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t1
private theorem n1309_0_0j2 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t2
private theorem n1309_0_0j3 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t3
private theorem n1309_0_0j5 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t5
private theorem n1309_0_0j6 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1309_0_0v (fun _ => activeSpan113) n1309_0_0t6
private theorem n1309_0_0j7 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t7
private theorem n1309_0_0j8 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t8
private theorem n1309_0_0j9 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t9
private theorem n1309_0_0j10 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1309_0_0v (by simp) n1309_0_0t10
private theorem n1309_0_0j4 : SpanFeatureComponent (atomOwner ⟨1309,by decide⟩) 113 (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) (⟨119535963,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1309_valid endpointValue1310_valid endpointPass1309_4
theorem atomReplay1309 : Numerics.SpanFeatureBounds (atomOwner ⟨1309,by decide⟩) (atomSpan ⟨1309,by decide⟩) (atomLeft ⟨1309,by decide⟩) (atomRight ⟨1309,by decide⟩) := by
  have hs : atomSpan ⟨1309,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1309,by decide⟩ = (⟨25819726411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1309,by decide⟩ = (⟨119535963,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1309_0_0j0
  · exact n1309_0_0j1
  · exact n1309_0_0j2
  · exact n1309_0_0j3
  · exact n1309_0_0j4
  · exact n1309_0_0j5
  · exact n1309_0_0j6
  · exact n1309_0_0j7
  · exact n1309_0_0j8
  · exact n1309_0_0j9
  · exact n1309_0_0j10
private theorem n1310_0_0j0 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t0
private theorem n1310_0_0j1 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t1
private theorem n1310_0_0j2 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t2
private theorem n1310_0_0j3 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t3
private theorem n1310_0_0j5 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t5
private theorem n1310_0_0j6 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1310_0_0v (fun _ => activeSpan113) n1310_0_0t6
private theorem n1310_0_0j7 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t7
private theorem n1310_0_0j8 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t8
private theorem n1310_0_0j9 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t9
private theorem n1310_0_0j10 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1310_0_0v (by simp) n1310_0_0t10
private theorem n1310_0_0j4 : SpanFeatureComponent (atomOwner ⟨1310,by decide⟩) 113 (⟨119535963,209715200,by decide,by decide⟩ : ℚ) (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1310_valid endpointValue1311_valid endpointPass1310_4
theorem atomReplay1310 : Numerics.SpanFeatureBounds (atomOwner ⟨1310,by decide⟩) (atomSpan ⟨1310,by decide⟩) (atomLeft ⟨1310,by decide⟩) (atomRight ⟨1310,by decide⟩) := by
  have hs : atomSpan ⟨1310,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1310,by decide⟩ = (⟨119535963,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1310,by decide⟩ = (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1310_0_0j0
  · exact n1310_0_0j1
  · exact n1310_0_0j2
  · exact n1310_0_0j3
  · exact n1310_0_0j4
  · exact n1310_0_0j5
  · exact n1310_0_0j6
  · exact n1310_0_0j7
  · exact n1310_0_0j8
  · exact n1310_0_0j9
  · exact n1310_0_0j10
private theorem n1311_0_0j0 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t0
private theorem n1311_0_0j1 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t1
private theorem n1311_0_0j2 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t2
private theorem n1311_0_0j3 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t3
private theorem n1311_0_0j5 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t5
private theorem n1311_0_0j6 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1311_0_0v (fun _ => activeSpan113) n1311_0_0t6
private theorem n1311_0_0j7 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t7
private theorem n1311_0_0j8 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t8
private theorem n1311_0_0j9 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t9
private theorem n1311_0_0j10 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1311_0_0v (by simp) n1311_0_0t10
private theorem n1311_0_0j4 : SpanFeatureComponent (atomOwner ⟨1311,by decide⟩) 113 (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) (⟨6303673,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1311_valid endpointValue1312_valid endpointPass1311_4
theorem atomReplay1311 : Numerics.SpanFeatureBounds (atomOwner ⟨1311,by decide⟩) (atomSpan ⟨1311,by decide⟩) (atomLeft ⟨1311,by decide⟩) (atomRight ⟨1311,by decide⟩) := by
  have hs : atomSpan ⟨1311,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1311,by decide⟩ = (⟨25819807409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1311,by decide⟩ = (⟨6303673,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1311_0_0j0
  · exact n1311_0_0j1
  · exact n1311_0_0j2
  · exact n1311_0_0j3
  · exact n1311_0_0j4
  · exact n1311_0_0j5
  · exact n1311_0_0j6
  · exact n1311_0_0j7
  · exact n1311_0_0j8
  · exact n1311_0_0j9
  · exact n1311_0_0j10

theorem replayPart40 : CoversIndices AtomReplayed 1280 1312 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1280 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1280
  · intro h
    exact atomReplay1281
  · intro h
    exact atomReplay1282
  · intro h
    exact atomReplay1283
  · intro h
    exact atomReplay1284
  · intro h
    exact atomReplay1285
  · intro h
    exact atomReplay1286
  · intro h
    exact atomReplay1287
  · intro h
    exact atomReplay1288
  · intro h
    exact atomReplay1289
  · intro h
    exact atomReplay1290
  · intro h
    exact atomReplay1291
  · intro h
    exact atomReplay1292
  · intro h
    exact atomReplay1293
  · intro h
    exact atomReplay1294
  · intro h
    exact atomReplay1295
  · intro h
    exact atomReplay1296
  · intro h
    exact atomReplay1297
  · intro h
    exact atomReplay1298
  · intro h
    exact atomReplay1299
  · intro h
    exact atomReplay1300
  · intro h
    exact atomReplay1301
  · intro h
    exact atomReplay1302
  · intro h
    exact atomReplay1303
  · intro h
    exact atomReplay1304
  · intro h
    exact atomReplay1305
  · intro h
    exact atomReplay1306
  · intro h
    exact atomReplay1307
  · intro h
    exact atomReplay1308
  · intro h
    exact atomReplay1309
  · intro h
    exact atomReplay1310
  · intro h
    exact atomReplay1311
end Frankl.CertificateFeature
